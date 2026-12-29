import CritFPTAS.SCClockExtDefs

/-!
# CLOCK-DISCRETE, part 6 (v1, after the statement review): additions proved at freeze time

Spin-core shared node CLOCK-DISCRETE (`reports/SCCLOCK-design.md` §§9–10). **Sorry-free.** These are
the statement-review additions whose proofs were already available when they were frozen (reviewer
scratch proofs, one-line corollaries, or the round-0 consumer check). The open additions are in
`SCClockNodes.lean`.

* **LIM, sequence form** (review item 1): `le_of_seq_le_add`, `tendsto_gridHit`,
  `le_of_gridHit_le_add`. Source (`G1-clocks.md` §6 item 6): "letting `ε → 0` is the elementary step
  `∀ε>0, X ≤ Y + C_nε ⇒ X ≤ Y`"; used along the grid-hitting sequence `ε_j = 1 − e^{−τ/j}` of
  `gridT_hit`, where the bound is only known along the sequence.
* **PIN alignment** (review item 5c): `jump_expansion_insert`, `postE_pin_union` (both forms
  `A ∪ {z}` and `insert z A` available for `jump_expansion` and `postE_pin`).
* **Summed remainders and discrete Gronwall** (review item 4): `qexp_sum_le` (QEXP + COUNT: the summed
  `O(ε²)` remainder of `Q_k` is `O(ε)` uniformly in the number of steps), `gronwall_rec` (record-level
  discrete Gronwall from TOWER). Source (`G1-clocks.md` §6 item 6): "Summed over `K = ⌈δ/ε⌉` steps, the
  remainders total `O_n(ε)`."
* **(C37) base value** `logLik_nil` ("Both `S` and `ℓ` start at zero", clocks §10.1).
* **The (C9) instance** (round-0 consumer check, now in the library; `C9.c9_algebra`, `C9.Ymat_step`,
  `C9.c9_step`, `C9.c9_err`, `C9.c9_sum`). Source (`clocks.md` §4): "taking expectations of the product
  differential of `B_tY_tB_tᵀ` gives (C9) … The mixed short and long terms cancel identically."

API promotion (review item 3): the helpers `sum_recs_recW_mul` (`SCClock.lean`; MARG per
configuration: the per-configuration product-Bernoulli law of `A_K`), `transProb_single_bounds`,
`postMean_succ_sub_le`, `postCov_eq_mul_jump`, `unannOcc_le_card` (`SCClockEst.lean`) are part of the
frozen v1 API (statements frozen with those files; design log §9.2); the missing no-announcement
expansion `transProb_empty_bounds` is an open statement of `SCClockNodes.lean`.

Reuse: reviewer scratch `scratch/snclockrev/LimSeqRev.lean`, `ComposeRev.lean` (`qexp_sum_le`),
`GronwallRev.lean`; round-0 scratch `scratch/snclock/C9Check.lean`; Mathlib `ge_of_tendsto`,
`tendsto_natCast_atTop_atTop`, `Real.continuous_exp`, the `module` tactic, `Matrix.transpose_mul`,
`Matrix.mul_sum`, `Matrix.sum_mul`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock

open Finset Filter Topology

/-! ### LIM along a sequence (review item 1) -/

/-- **LIM, sequence form.** If `X ≤ Y + C e_j` eventually along a sequence `e_j → 0`, with `C` fixed
before the sequence, then `X ≤ Y`. -/
theorem le_of_seq_le_add {X Y C : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, X ≤ Y + C * e j) : X ≤ Y := by
  have ht : Tendsto (fun j => Y + C * e j) atTop (𝓝 Y) := by
    simpa using (tendsto_const_nhds (x := Y)).add (he.const_mul C)
  exact ge_of_tendsto ht h

/-- The grid-hitting step sizes `ε_j = 1 − e^{−τ/j}` of `gridT_hit` tend to `0`. -/
theorem tendsto_gridHit (τ : ℝ) :
    Tendsto (fun j : ℕ => 1 - Real.exp (-(τ / j))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => τ / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun j : ℕ => Real.exp (-(τ / j))) atTop (𝓝 1) := by
    have h1n : Tendsto (fun j : ℕ => -(τ / (j : ℝ))) atTop (𝓝 0) := by simpa using h1.neg
    have := (Real.continuous_exp.tendsto 0).comp h1n
    simpa [Function.comp_def] using this
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2

/-- **LIM along the grid-hitting sequence.** If `X ≤ Y + C ε_j` for all large `j`, where
`ε_j = 1 − e^{−τ/j}` (so that `τ` is exactly the grid time `t_j` of `ε_j`, `gridT_hit`), then
`X ≤ Y`. -/
theorem le_of_gridHit_le_add {X Y C τ : ℝ}
    (h : ∀ᶠ j : ℕ in atTop, X ≤ Y + C * (1 - Real.exp (-(τ / j)))) : X ≤ Y :=
  le_of_seq_le_add (tendsto_gridHit τ) h

namespace ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-! ### PIN alignment (review item 5c) -/

/-- **JUMP** in the `insert` form of `postE_pin`: `|m_{insert z A,k+1}(x) − m_{A,k}(x) −
C_k(x,z)/p_k(z)| ≤ 2|S|ε`. -/
theorem jump_expansion_insert (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) {z : V} (hzA : z ∉ A)
    (hz : 0 < M.postMean A k z) (x : V) :
    |M.postMean (insert z A) (k + 1) x - M.postMean A k x -
        M.postCov A k x z / M.postMean A k z| ≤ 2 * (M.S.card : ℝ) * M.ε := by
  have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
  rw [← hAz]
  exact jump_expansion hM hA hεn k hzA hz x

/-- **PIN** in the `A ∪ {z}` form of `postE_mix`/`quadVar`:
`E_{A,k}[σ_z f] = p_k(z) · E_{A ∪ {z}, k}[f]`. -/
theorem postE_pin_union (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {z : V} (hzA : z ∉ A) (f : Finset V → ℝ) :
    M.postE A k (fun I => occ z I * f I) = M.postMean A k z * M.postE (A ∪ {z}) k f := by
  have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
  rw [hAz]
  exact postE_pin hM hA k hzA f

/-! ### Summed remainders and the discrete Gronwall step (review item 4) -/

/-- **QEXP summed (QEXP + COUNT).** The summed `O(ε²)` remainder of `Q_k` over any number of steps
is at most `16 |S| |B ∩ S| ε`, uniformly in `K` (the infinite-horizon claim for (O1)). -/
theorem qexp_sum_le (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (K : ℕ) (x y : V) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
      |M.quadVar (annSet r) k x y -
        M.ε * ∑ z ∈ M.B, M.postCov (annSet r) k x z * M.postCov (annSet r) k z y /
          M.postMean (annSet r) k z| ≤
      16 * (M.S.card : ℝ) * M.ε * ((M.B ∩ M.S).card : ℝ) := by
  have hε0 := hM.eps_nonneg
  have step : ∀ k ∈ range K, ∀ r ∈ M.recs k, M.recordProb r *
      |M.quadVar (annSet r) k x y -
        M.ε * ∑ z ∈ M.B, M.postCov (annSet r) k x z * M.postCov (annSet r) k z y /
          M.postMean (annSet r) k z| ≤
      16 * (M.S.card : ℝ) * M.ε * (M.ε * (M.recordProb r * M.unannOcc (annSet r) k)) := by
    intro k _ r _
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · have hA := (annSet_valid hM h0).1
      have hq := quadVar_expansion hM hA hεn k x y
      have hP := recordProb_nonneg hM r
      calc M.recordProb r * |_| ≤
            M.recordProb r * (16 * (M.S.card : ℝ) * M.unannOcc (annSet r) k * M.ε ^ 2) :=
            mul_le_mul_of_nonneg_left hq hP
        _ = _ := by ring
  calc _ ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k,
        16 * (M.S.card : ℝ) * M.ε * (M.ε * (M.recordProb r * M.unannOcc (annSet r) k)) :=
        sum_le_sum fun k hk => sum_le_sum fun r hr => step k hk r hr
    _ = 16 * (M.S.card : ℝ) * M.ε *
          (M.ε * ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.unannOcc (annSet r) k) := by
        simp only [← mul_sum]
    _ = 16 * (M.S.card : ℝ) * M.ε * ∑ r ∈ M.recs K, M.recordProb r * ((annSet r).card : ℝ) := by
        rw [announce_count hM K]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (expected_ann_le hM K)
        have : (0 : ℝ) ≤ M.S.card := Nat.cast_nonneg _
        positivity

/-- **Discrete Gronwall on records** (the step behind (C17), (C37), (O1)): if
`E[F(record_{k+1}) | F_k] ≤ c_k F(record_k)` on every record of positive probability, then
`E[F(record_K)] ≤ (∏_{k<K} c_k) F([])`. -/
theorem gronwall_rec (hM : M.Valid) (F : List (Finset V) → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (h : ∀ k, ∀ r ∈ M.recs k, M.recordProb r ≠ 0 →
      ∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * F (N :: r) ≤ c k * F r) :
    ∀ K, ∑ r ∈ M.recs K, M.recordProb r * F r ≤ (∏ k ∈ range K, c k) * F [] := by
  intro K
  induction K with
  | zero =>
    have h1 : M.recordProb [] = 1 := by simpa [ClockData.recs] using sum_recordProb hM 0
    simp [ClockData.recs, h1]
  | succ K ih =>
    rw [sum_recs_succ hM K, prod_range_succ]
    calc ∑ r ∈ M.recs K, M.recordProb r *
          ∑ N ∈ M.B.powerset, M.transProb (annSet r) K N * F (N :: r)
        ≤ ∑ r ∈ M.recs K, M.recordProb r * (c K * F r) := by
          refine sum_le_sum fun r hr => ?_
          by_cases h0 : M.recordProb r = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (h K r hr h0) (recordProb_nonneg hM r)
      _ = c K * ∑ r ∈ M.recs K, M.recordProb r * F r := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ ≤ c K * ((∏ k ∈ range K, c k) * F []) := mul_le_mul_of_nonneg_left ih (hc K)
      _ = _ := by ring

/-- **(C37) base value.** The log likelihood of the empty record is `0` ("Both `S` and `ℓ` start at
zero", clocks §10.1). -/
theorem logLik_nil (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) :
    M.logLik J Bs [] = 0 := by
  have h1 : ∀ i ∈ J, Real.log ((M.restrictB (Bs i)).recordProb (recRestrict (Bs i) [])) = 0 := by
    intro i _
    have : recRestrict (Bs i) ([] : List (Finset V)) = [] := rfl
    rw [this, recordProb_nil (restrictB_valid hM (Bs i)), Real.log_one]
  unfold logLik
  rw [sum_eq_zero h1, recordProb_nil hM, Real.log_one, sub_zero]

end ClockData

/-! ### The (C9) instance (round-0 consumer check, now in the library) -/

namespace C9

open Matrix ClockData

/-- **(C9) algebra**: the mixed short and long terms cancel identically. -/
theorem c9_algebra {ι : Type*} [Fintype ι] [DecidableEq ι] (Bk A Y R Rs Rl E : Matrix ι ι ℝ)
    (ε : ℝ) (hR : R = Rs + Rl) (hAY : A * Y = Rs * Rᵀ) (hY : Yᵀ = Y) :
    (Bk * (1 + ε • A)) * (Y - ε • (R * Rᵀ) - E) * (Bk * (1 + ε • A))ᵀ =
      Bk * Y * Bkᵀ + ε • (Bk * (Rs * Rsᵀ - Rl * Rlᵀ) * Bkᵀ) +
        Bk * (ε ^ 2 • (A * Y * Aᵀ - A * (R * Rᵀ) - R * Rᵀ * Aᵀ) - ε ^ 3 • (A * (R * Rᵀ) * Aᵀ)
          - (1 + ε • A) * E * (1 + ε • A)ᵀ) * Bkᵀ := by
  have hYA : Y * Aᵀ = R * Rsᵀ := by
    have h := congrArg Matrix.transpose hAY
    rw [transpose_mul, transpose_mul, transpose_transpose, hY] at h
    exact h
  have key : A * Y + Y * Aᵀ - R * Rᵀ = Rs * Rsᵀ - Rl * Rlᵀ := by
    rw [hAY, hYA, hR, transpose_add]
    simp only [add_mul, mul_add]
    abel
  have inner : (1 + ε • A) * (Y - ε • (R * Rᵀ) - E) * (1 + ε • A)ᵀ =
      Y + ε • (A * Y + Y * Aᵀ - R * Rᵀ) +
        (ε ^ 2 • (A * Y * Aᵀ - A * (R * Rᵀ) - R * Rᵀ * Aᵀ) - ε ^ 3 • (A * (R * Rᵀ) * Aᵀ)
          - (1 + ε • A) * E * (1 + ε • A)ᵀ) := by
    simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, sub_mul, mul_sub,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul,
      Matrix.mul_assoc]
    module
  rw [transpose_mul, ← key]
  calc Bk * (1 + ε • A) * (Y - ε • (R * Rᵀ) - E) * ((1 + ε • A)ᵀ * Bkᵀ)
      = Bk * ((1 + ε • A) * (Y - ε • (R * Rᵀ) - E) * (1 + ε • A)ᵀ) * Bkᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [inner]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ClockData V}

theorem postCov_symm (A : Finset V) (k : ℕ) (x y : V) :
    M.postCov A k x y = M.postCov A k y x := by
  unfold postCov
  have : (fun I => occ x I * occ y I) = (fun I => occ y I * occ x I) := by
    funext I; ring
  rw [this]; ring

theorem Ymat_symm (A : Finset V) (k : ℕ) : (Ymat M A k)ᵀ = Ymat M A k := by
  ext x y
  simp only [transpose_apply, Ymat, postCov_symm (M := M) A k y x, mul_comm (M.a y)]

/-- **Discrete drift of `Y`** (from `postCov_total`): `E[Y_{k+1} | F_k] = Y_k − Λ⁻¹Q_kΛ⁻¹`. -/
theorem Ymat_step (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    ∑ N ∈ M.B.powerset, M.transProb A k N • Ymat M (A ∪ N) (k + 1) = Ymat M A k - Qmat M A k := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Ymat, Qmat]
  rw [postCov_total hM hA k x y, add_div, add_sub_cancel_right, sum_div]
  simp only [mul_div_assoc]

/-- **(C9), one discrete step.** With `B_{k+1} = B_k(I + εA_k)` predictable, `R = R^s + R^l` and
`A_k Y_k = R^s Rᵀ`: `E[B_{k+1}Y_{k+1}B_{k+1}ᵀ | F_k] = B_kY_kB_kᵀ + ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ +
B_k(rem)B_kᵀ`, `rem` explicit in `A_k`, `R`, `Y_k` and `E = Λ⁻¹Q_kΛ⁻¹ − εRRᵀ`. -/
theorem c9_step (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (Bk Ak R Rs Rl : Matrix V V ℝ) (hR : R = Rs + Rl)
    (hAY : Ak * Ymat M A k = Rs * Rᵀ) :
    ∑ N ∈ M.B.powerset, M.transProb A k N •
        ((Bk * (1 + M.ε • Ak)) * Ymat M (A ∪ N) (k + 1) * (Bk * (1 + M.ε • Ak))ᵀ) =
      Bk * Ymat M A k * Bkᵀ + M.ε • (Bk * (Rs * Rsᵀ - Rl * Rlᵀ) * Bkᵀ) +
        Bk * (M.ε ^ 2 • (Ak * Ymat M A k * Akᵀ - Ak * (R * Rᵀ) - R * Rᵀ * Akᵀ) -
          M.ε ^ 3 • (Ak * (R * Rᵀ) * Akᵀ) -
          (1 + M.ε • Ak) * (Qmat M A k - M.ε • (R * Rᵀ)) * (1 + M.ε • Ak)ᵀ) * Bkᵀ := by
  have hsum : ∑ N ∈ M.B.powerset, M.transProb A k N •
        ((Bk * (1 + M.ε • Ak)) * Ymat M (A ∪ N) (k + 1) * (Bk * (1 + M.ε • Ak))ᵀ) =
      (Bk * (1 + M.ε • Ak)) *
        (∑ N ∈ M.B.powerset, M.transProb A k N • Ymat M (A ∪ N) (k + 1)) *
          (Bk * (1 + M.ε • Ak))ᵀ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun N _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum, Ymat_step hM hA k]
  have hsplit : Ymat M A k - Qmat M A k =
      Ymat M A k - M.ε • (R * Rᵀ) - (Qmat M A k - M.ε • (R * Rᵀ)) := by abel
  rw [hsplit]
  exact c9_algebra Bk Ak (Ymat M A k) R Rs Rl _ M.ε hR hAY (Ymat_symm A k)

/-- **The `O(ε²)` error of (C9)** (from `quadVar_expansion`): with `R Rᵀ = Λ⁻¹(C P⁺ C)Λ⁻¹`,
`|(Λ⁻¹Q_kΛ⁻¹ − εRRᵀ)(x,y)| ≤ 16|S| Π_k ε² / |a_x a_y|`. -/
theorem c9_err (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (R : Matrix V V ℝ) (hRR : R * Rᵀ = Pmat M A k)
    (x y : V) :
    |(Qmat M A k - M.ε • (R * Rᵀ)) x y| ≤
      16 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 / |M.a x * M.a y| := by
  rw [hRR]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Qmat, Pmat]
  rw [mul_div_assoc', ← sub_div, abs_div]
  exact div_le_div_of_nonneg_right (quadVar_expansion hM hA hεn k x y) (abs_nonneg _)

/-- **(C9) summed** (entrywise, exact). For an adapted family `B : records → matrices` with
`B (N :: r) = B r (I + ε A r)` and data `A, R, R^s, R^l` as in `c9_step` at every record:
`E[B_KY_KB_Kᵀ] = Y_0 + ∑_{k<K} E[ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ + B_k rem_k B_kᵀ]`. -/
theorem c9_sum (hM : M.Valid) (Bf Af Rf Rsf Rlf : List (Finset V) → Matrix V V ℝ)
    (hB0 : Bf [] = 1) (hBs : ∀ N r, Bf (N :: r) = Bf r * (1 + M.ε • Af r))
    (hR : ∀ r, Rf r = Rsf r + Rlf r)
    (hAY : ∀ r, Af r * Ymat M (annSet r) r.length = Rsf r * (Rf r)ᵀ) (K : ℕ) (x y : V) :
    ∑ r ∈ M.recs K, M.recordProb r * (Bf r * Ymat M (annSet r) K * (Bf r)ᵀ) x y =
      Ymat M ∅ 0 x y + ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        ((M.ε • (Bf r * (Rsf r * (Rsf r)ᵀ - Rlf r * (Rlf r)ᵀ) * (Bf r)ᵀ) +
          Bf r * (M.ε ^ 2 • (Af r * Ymat M (annSet r) k * (Af r)ᵀ - Af r * (Rf r * (Rf r)ᵀ) -
              Rf r * (Rf r)ᵀ * (Af r)ᵀ) - M.ε ^ 3 • (Af r * (Rf r * (Rf r)ᵀ) * (Af r)ᵀ) -
            (1 + M.ε • Af r) * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) *
              (1 + M.ε • Af r)ᵀ) * (Bf r)ᵀ : Matrix V V ℝ) x y) := by
  induction K with
  | zero =>
    have h1 : M.recordProb [] = 1 := by
      have := sum_recordProb hM 0
      simpa [ClockData.recs] using this
    simp [ClockData.recs, h1, hB0, annSet]
  | succ K ih =>
    rw [sum_recs_succ hM K, sum_range_succ, ← add_assoc, ← ih, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hlen := length_of_mem_recs hr
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · obtain ⟨hA, _⟩ := annSet_valid hM h0
      rw [← mul_add]
      congr 1
      have hAY' : Af r * Ymat M (annSet r) K = Rsf r * (Rf r)ᵀ := by rw [← hlen]; exact hAY r
      have hent := congrFun (congrFun (c9_step hM hA K (Bf r) (Af r) (Rf r) (Rsf r) (Rlf r) (hR r)
        hAY') x) y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
      simp only [hBs, annSet]
      rw [hent]
      simp only [Matrix.add_apply]
      ring

end C9

end CritFPTAS.SCClock
