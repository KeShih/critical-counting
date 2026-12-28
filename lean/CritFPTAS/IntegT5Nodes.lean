import CritFPTAS.IntegT5Sub
import CritFPTAS.IntegT5Real
import CritFPTAS.IntegT4CITR
import CritFPTAS.LinOracleTRep
import CritFPTAS.AHHidden

/-!
# Satisfiability of `CompressSpecT`, part 3: the nodes and the target

Design: `formalization/reports/I5-design.md`.  Inventory node SPEC-COMPRESS.

**Target** `exists_compressSpecT (hd : 2 ≤ d) : ∃ compress, CompressSpecT hd compress` — proved
here from the nodes below and N0 (`IntegT5.lean`).  The consumer is
`proposition_accuracy_of_approxHypT_compress` (PropositionCI.lean), whose last specification
hypothesis is `CompressSpecT hd compress` for an arbitrary `compress`.

## The DAG

```
   MIX exists_dsum (proved) ──────┐            REAL compress_real (proved; IntegT5Real, IntegT5Sub)
                                  │                    │      RAT exists_ratRep_read (proved)
                                  │                    │      │      KEYS size_le_of_mem_effKeys (proved)
                                  │                    ▼      ▼      ▼
                                  │               SINGLE compress_single (proved from REAL, RAT, KEYS)
                                  ▼                    │
                       EXIST compressExists_holds (proved from MIX, SINGLE)
                                  │      N0 compressSpecT_of_exists (IntegT5, proved)
                                  ▼
                       TARGET exists_compressSpecT (proved)
```

Round 1 status: **every node is proved** (standard axioms).  REAL is proved in `IntegT5Real.lean`
(`compress_real_proof`) from CUTSQ (`IntegT5Sub.cut_sq_err`, proved in round 1), ETRUNC, TELE and
BASIS; MIX, RAT, KEYS, SINGLE, EXIST, N0 were proved in round 0.

**Why the size is independent of the input.**  MIX turns the input mixture (any length, any
widths, any bits) into **one** contraction product with rational matrices and real endpoints
(block-diagonal sum, endpoints `√|c_i| u_i` and `sgn(c_i) √|c_i| v_i`), whose reading is the
input's evaluation.  REAL compresses that product to real unit data of width
`D ≤ ((n+t+2)/η)^C` — **no dependence on the input width** — by projections at the cuts chosen
from the covariance of the prefix vectors ((I18), with (I14) for the doubled table).  RAT rounds the
real data to an admissible certified rational product with **exactly one entry per effective key**
(`LOT.effKeys P 𝔗 t`: at most `t·n(d+2)·|Letter d|·(tabW+1)` keys, each of size `≤ t + tabW + 1` by
KEYS), width `D + D + D²` (certified dilation) and every rational of bit length
`≤ LOT.bitB D K` with `K = 2(t+2)⌈1/η⌉`.  None of these quantities sees the input.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

namespace CritFPTAS

namespace I5

variable {d : ℕ}

/-! ## Helpers for MIX (proved): block restrictions, the coefficient split -/

section DSum

variable {n : ℕ} (rr : Fin n → ℕ)

/-- The restriction to block `i` of `ℝ^{Σ_j r_j}`. -/
noncomputable def blockRes (i : Fin n) :
    EuclideanSpace ℝ (Σ j, Fin (rr j)) →L[ℝ] EuclideanSpace ℝ (Fin (rr i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun b => y.ofLp ⟨i, b⟩)
      map_add' := fun y z => by ext b; simp
      map_smul' := fun c y => by ext b; simp }

theorem blockRes_apply (i : Fin n) (y : EuclideanSpace ℝ (Σ j, Fin (rr j))) (b : Fin (rr i)) :
    (blockRes rr i y).ofLp b = y.ofLp ⟨i, b⟩ := rfl

theorem inner_sigma (y z : EuclideanSpace ℝ (Σ j, Fin (rr j))) :
    ⟪y, z⟫ = ∑ i, ⟪blockRes rr i y, blockRes rr i z⟫ := by
  rw [LOT.inner_euclid, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LOT.inner_euclid]
  rfl

theorem norm_sq_sigma (y : EuclideanSpace ℝ (Σ j, Fin (rr j))) :
    ‖y‖ ^ 2 = ∑ i, ‖blockRes rr i y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sigma]
  simp only [real_inner_self_eq_norm_sq]

/-- **The block-diagonal matrix is intertwined with each block.** -/
theorem blockRes_comm (Mb : ∀ i, Matrix (Fin (rr i)) (Fin (rr i)) ℚ) (i : Fin n) :
    blockRes rr i ∘L LOT.ratOpI (Matrix.blockDiagonal' Mb) = ratOp (Mb i) ∘L blockRes rr i := by
  ext y a
  simp only [ContinuousLinearMap.comp_apply, blockRes_apply, LOT.ratOpI_apply,
    LOT.ratOp_eq_ratOpI, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

end DSum

section DSumMain

variable {V : Type} [DecidableEq V]

theorem tableAgg_smul (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E) (a : ℝ) (u : E) :
    ∀ (t : ℕ) (w : Word d t), tableAgg P 𝔗 (a • u) M t w = a • tableAgg P 𝔗 u M t w
  | 0, _ => rfl
  | t + 1, w => by
    simp only [tableAgg]
    rw [tableAgg_smul P 𝔗 M a u t (Fin.tail w), map_smul]

theorem norm_pullE {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} (e : κ ≃ Fin r)
    (y : EuclideanSpace ℝ (Fin r)) : ‖LOT.pullE e y‖ = ‖y‖ := by
  have h : ‖LOT.pullE e y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [LOT.pullE_apply]
    exact Equiv.sum_comp e (fun j => y.ofLp j ^ 2)
  rw [← Real.sqrt_sq (norm_nonneg (LOT.pullE e y)), h, Real.sqrt_sq (norm_nonneg y)]

/-- The real coefficient split `a b = c`, `a² = b² = |c|`. -/
noncomputable def sqA (c : ℝ) : ℝ := Real.sqrt |c|
noncomputable def sqB (c : ℝ) : ℝ := c / Real.sqrt |c|

theorem sqA_mul_sqB (c : ℝ) : sqA c * sqB c = c := by
  unfold sqA sqB
  rcases eq_or_ne c 0 with h | h
  · simp [h]
  · have hs : Real.sqrt |c| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.2 h)
    field_simp

theorem sqA_sq (c : ℝ) : sqA c ^ 2 = |c| := by
  unfold sqA; exact Real.sq_sqrt (abs_nonneg c)

theorem sqB_sq (c : ℝ) : sqB c ^ 2 = |c| := by
  unfold sqB
  rcases eq_or_ne c 0 with h | h
  · simp [h]
  · rw [div_pow, Real.sq_sqrt (abs_nonneg c), ← sq_abs c]
    have : |c| ≠ 0 := abs_ne_zero.2 h
    field_simp

end DSumMain

/-! ## MIX: a mixture is one product with real endpoints (proved) -/

/-- **MIX — the input mixture as one contraction product** (integration.md §5, "Given any
explicitly specified rational product in the unit ball"; algorithm.md §4.2 "Use block sums, …
then §5 of the integration result").  An admissible mixture of gauge `≤ 1` evaluates, on every
problem and table, to the reading of one product with **rational** contraction matrices (the block
sum of the terms' matrices) and real unit endpoints (`⊕ √|c_i| u_i`, `⊕ sgn(c_i) √|c_i| v_i`).

Proof plan: `r = ∑_i r_i` via `Fintype.equivFin (Σ i, Fin r_i)`; `A κ` the reindexed
`Matrix.blockDiagonal'` of the `(m.comp i).mat κ`, a contraction (block certificate from the
terms' `ContrCert`s, or directly `‖⊕ A_i x_i‖² = ∑ ‖A_i x_i‖²`); the block embeddings intertwine
(`readFn_intertwine` per block, linearity of `tableAgg` in the start vector); `‖u‖² = ∑|c_i| ‖u_i‖²
≤ gauge ≤ 1`. -/
theorem exists_dsum {V : Type} [DecidableEq V] (m : MixRepT V d) (hm : m.Admissible)
    (hg : m.gauge ≤ 1) :
    ∃ (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ),
      (∀ κ, IsContrQ (A κ)) ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      ∀ (P : DirectedProblem V d) (𝔗 : PublicTable V d),
        readFn P 𝔗 u v (fun κ => ratOp (A κ)) = m.eval P 𝔗 := by
  classical
  let ι := Σ i, Fin ((fun i => (m.comp i).r) i)
  let e := Fintype.equivFin ι
  let B : TKey V d → Matrix ι ι ℚ := fun κ => Matrix.blockDiagonal' fun i => (m.comp i).mat κ
  let c : Fin m.len → ℝ := fun i => (m.coef i : ℝ)
  let uι : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun x : ι => sqA (c x.1) * (((m.comp x.1).u x.2 : ℚ) : ℝ))
  let vι : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun x : ι => sqB (c x.1) * (((m.comp x.1).v x.2 : ℚ) : ℝ))
  let uR : EuclideanSpace ℝ (Fin (Fintype.card ι)) := WithLp.toLp 2 (fun j => uι.ofLp (e.symm j))
  let vR : EuclideanSpace ℝ (Fin (Fintype.card ι)) := WithLp.toLp 2 (fun j => vι.ofLp (e.symm j))
  have hpu : LOT.pullE e uR = uι := by
    ext k; simp [uR, LOT.pullE_apply]
  have hpv : ∀ y, ⟪vR, y⟫ = ⟪vι, LOT.pullE e y⟫ := by
    intro y
    rw [LOT.inner_euclid, LOT.inner_euclid]
    simp only [vR, LOT.pullE_apply]
    exact (Equiv.sum_comp e (fun j => vι.ofLp (e.symm j) * y.ofLp j)).symm.trans (by simp)
  have hnu : ‖uR‖ = ‖uι‖ := by rw [← norm_pullE e uR, hpu]
  have hnv : ‖vR‖ = ‖vι‖ := by
    have : LOT.pullE e vR = vι := by ext k; simp [vR, LOT.pullE_apply]
    rw [← norm_pullE e vR, this]
  have hbu : ∀ i, blockRes (fun i => (m.comp i).r) i uι = sqA (c i) • ratVec (m.comp i).u := by
    intro i; ext b; rfl
  have hbv : ∀ i, blockRes (fun i => (m.comp i).r) i vι = sqB (c i) • ratVec (m.comp i).v := by
    intro i; ext b; rfl
  have hsum1 : ∑ i, |c i| ≤ 1 := by
    have : ((m.gauge : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hg
    simpa [MixRepT.gauge, c] using this
  refine ⟨Fintype.card ι, uR, vR, fun κ => LOT.reM e (B κ), fun κ x => ?_, ?_, ?_, fun P 𝔗 => ?_⟩
  · -- the block sum is a contraction
    have hB : ∀ y : EuclideanSpace ℝ ι, ‖LOT.ratOpI (B κ) y‖ ≤ ‖y‖ := by
      intro y
      have key : ‖LOT.ratOpI (B κ) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_sigma (fun i => (m.comp i).r), norm_sq_sigma (fun i => (m.comp i).r)]
        refine Finset.sum_le_sum fun i _ => ?_
        have hc := congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ]
            EuclideanSpace ℝ (Fin (m.comp i).r) => f y)
          (blockRes_comm (fun i => (m.comp i).r) (fun i => (m.comp i).mat κ) i)
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (CPRepT.isContrQ_mat (hm i) κ _) 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key
    have hc := congrArg (fun f : EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ]
        EuclideanSpace ℝ ι => f x) (LOT.pullE_comm e (B κ))
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← norm_pullE e (ratOp (LOT.reM e (B κ)) x), hc, ← norm_pullE e x]
    exact hB _
  · -- `‖u‖ ≤ 1`
    rw [hnu]
    have key : ‖uι‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_sigma (fun i => (m.comp i).r), one_pow]
      calc ∑ i, ‖blockRes (fun i => (m.comp i).r) i uι‖ ^ 2 ≤ ∑ i, |c i| :=
            Finset.sum_le_sum fun i _ => by
              rw [hbu i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sqA_sq]
              have h1 : ‖ratVec (m.comp i).u‖ ≤ 1 := (CPRepT.unitData (hm i)).1
              have h2 : ‖ratVec (m.comp i).u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ratVec (m.comp i).u)]
              nlinarith [abs_nonneg (c i)]
        _ ≤ 1 := hsum1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 key
  · -- `‖v‖ ≤ 1`
    rw [hnv]
    have key : ‖vι‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_sigma (fun i => (m.comp i).r), one_pow]
      calc ∑ i, ‖blockRes (fun i => (m.comp i).r) i vι‖ ^ 2 ≤ ∑ i, |c i| :=
            Finset.sum_le_sum fun i _ => by
              rw [hbv i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sqB_sq]
              have h1 : ‖ratVec (m.comp i).v‖ ≤ 1 := (CPRepT.unitData (hm i)).2.1
              have h2 : ‖ratVec (m.comp i).v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ratVec (m.comp i).v)]
              nlinarith [abs_nonneg (c i)]
        _ ≤ 1 := hsum1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 key
  · -- the reading is the mixture
    have h1 : readFn P 𝔗 uR vR (fun κ => ratOp (LOT.reM e (B κ))) =
        readFn P 𝔗 uι vι (fun κ => LOT.ratOpI (B κ)) :=
      readFn_intertwine (E := EuclideanSpace ℝ ι) (E' := EuclideanSpace ℝ (Fin (Fintype.card ι)))
        P 𝔗 (LOT.pullE e) (M := fun κ => LOT.ratOpI (B κ))
        (M' := fun κ => ratOp (LOT.reM e (B κ))) (fun κ => LOT.pullE_comm e (B κ)) hpu hpv
    rw [h1]
    funext t w
    have hblk : ∀ i, blockRes (fun i => (m.comp i).r) i
        (tableAgg P 𝔗 uι (toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k) t w) =
        sqA (c i) • tableAgg P 𝔗 (ratVec (m.comp i).u) (toTM (m.comp i).ops 𝔗.k) t w := by
      intro i
      rw [tableAgg_intertwine (E := EuclideanSpace ℝ (Fin (m.comp i).r))
        (E' := EuclideanSpace ℝ ι) P 𝔗 (blockRes (fun i => (m.comp i).r) i)
        (M := toTM (m.comp i).ops 𝔗.k) (M' := toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k)
        (fun j p c' ℓ o => blockRes_comm (fun i => (m.comp i).r) _ i) (hbu i).symm t w]
      exact tableAgg_smul P 𝔗 (toTM (m.comp i).ops 𝔗.k) (sqA (c i)) (ratVec (m.comp i).u) t w
    show ⟪vι, tableAgg P 𝔗 uι (toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k) t w⟫ =
      ∑ i, ((m.coef i : ℚ) : ℝ) * (m.comp i).eval P 𝔗 t w
    rw [inner_sigma (fun i => (m.comp i).r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hblk i, hbv i, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_comm (sqB (c i)), sqA_mul_sqB]
    rfl


/-! ## REAL: compression to real data of input-independent width (proved in `IntegT5Real`) -/

/-- **REAL — compression of one product in the live second norm** (integration.md §5, first
paragraph: "Given any explicitly specified rational product in the unit ball, we return a … product
in the same ball of width … bounded by fixed polynomials in `n, 1/η` and table size, independent of
the given widths. Its error in the live second norm is at most `η`.").  Real (not yet rational)
output; the rounding is RAT.

For all table constants there is `C` such that for every table with these constants, level `t`,
`η ∈ (0, 1]` and every product with rational contraction matrices `A` and real unit endpoints of
**any** width `r`, there are real unit key-space data on `EuclideanSpace ℝ (Fin D)` with
`D ≤ ((n + t + 2)/η)^C` whose reading is within `η` of the given one in the level-`t` live norm.

Proof plan (I5-design.md §3): projections `Π_s` at the cuts `s < t` chosen sequentially by ETRUNC
from the prefix vectors of `echain` (earlier projections included), at accuracy `γ⁴` with
`ε, γ` from CUTSQ so that each cut costs `≤ η/(t+1)` (TELE); `Π_t` = projection onto `span v`;
the projected operators `Π_{j+1} M Π_j` map into `W = ⨆_{j ≤ t} W_j`, so BASIS gives width
`finrank W ≤ ∑ finrank W_j ≤ (t+1) γ^{-8} + 1`. -/
theorem compress_real (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 → ∀ (t : ℕ) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ),
        (∀ κ, IsContrQ (A κ)) → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ∃ (D : ℕ) (u' v' : EuclideanSpace ℝ (Fin D))
          (M' : TKey V d → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)),
          UnitData u' v' M' ∧ (D : ℝ) ≤ (((Fintype.card V : ℝ) + t + 2) / η) ^ C ∧
          (P.toTree hd).levelNormSq
            (readFn P 𝔗 u v (fun κ => ratOp (A κ)) - readFn P 𝔗 u' v' M') t ≤ η ^ 2 := by
  exact compress_real_proof hd a CJ k₀ ha hCJ

/-! ## Helpers for RAT (proved): the Lipschitz bound of readings, a key-sum size bound -/

section RatHelpers

/-- A weighted average of differences is at most the largest difference. -/
theorem norm_wsum_sub_le {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset α)
    (a : α → ℝ) (X Y : α → F) {δ : ℝ} (ha : ∀ T ∈ S, 0 ≤ a T) (ha1 : ∑ T ∈ S, a T = 1)
    (h : ∀ T ∈ S, ‖X T - Y T‖ ≤ δ) : ‖∑ T ∈ S, a T • X T - ∑ T ∈ S, a T • Y T‖ ≤ δ := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ T ∈ S, (a T • X T - a T • Y T)‖ ≤ ∑ T ∈ S, ‖a T • X T - a T • Y T‖ := norm_sum_le _ _
    _ ≤ ∑ T ∈ S, a T * δ := Finset.sum_le_sum fun T hT => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha T hT)]
        exact mul_le_mul_of_nonneg_left (h T hT) (ha T hT)
    _ = δ := by rw [← Finset.sum_mul, ha1, one_mul]

variable {V : Type*} [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two table steps with matrices `δ`-close are `δ`-close. -/
theorem norm_tableStep_sub_le (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {M M' : TableMats V d 𝔗.k E} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j p c ℓ o, ‖M j p c ℓ o - M' j p c ℓ o‖ ≤ δ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    ‖tableStep P 𝔗 M w ℓ - tableStep P 𝔗 M' w ℓ‖ ≤ δ := by
  unfold tableStep
  cases P.run w with
  | none => simpa using hδ0
  | some st =>
    exact norm_wsum_sub_le _ _ _ _ (fun T _ => 𝔗.prod_law_nonneg _ _ _ _ T)
      (𝔗.sum_prod_law _ _ _ _) (fun T _ => hδ _ _ _ _ _)

/-- **Lipschitz bound of aggregates** in the data (contractions). -/
theorem norm_tableAgg_sub_le (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {M M' : TableMats V d 𝔗.k E} (hM : ∀ j p c ℓ o, ‖M j p c ℓ o‖ ≤ 1)
    (hM' : ∀ j p c ℓ o, ‖M' j p c ℓ o‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j p c ℓ o, ‖M j p c ℓ o - M' j p c ℓ o‖ ≤ δ) {u u' : E} (hu' : ‖u'‖ ≤ 1) :
    ∀ (t : ℕ) (w : Word d t),
      ‖tableAgg P 𝔗 u M t w - tableAgg P 𝔗 u' M' t w‖ ≤ ‖u - u'‖ + t * δ
  | 0, _ => by simp [tableAgg]
  | t + 1, w => by
    have ih := norm_tableAgg_sub_le P 𝔗 hM hM' hδ0 hδ (u := u) hu' t (Fin.tail w)
    simp only [tableAgg]
    set x := tableAgg P 𝔗 u M t (Fin.tail w)
    set x' := tableAgg P 𝔗 u' M' t (Fin.tail w)
    set S := tableStep P 𝔗 M (Fin.tail w) (w 0)
    set S' := tableStep P 𝔗 M' (Fin.tail w) (w 0)
    have hx' : ‖x'‖ ≤ 1 := (tableAgg_norm_le P 𝔗 hM' t _).trans hu'
    have e1 : S x - S' x' = S (x - x') + (S - S') x' := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
    have e2 : ‖S (x - x')‖ ≤ ‖x - x'‖ := by
      calc ‖S (x - x')‖ ≤ 1 * ‖x - x'‖ :=
            S.le_of_opNorm_le (tableStep_norm_le P 𝔗 hM _ _) _
        _ = ‖x - x'‖ := one_mul _
    have e3 : ‖(S - S') x'‖ ≤ δ := by
      calc ‖(S - S') x'‖ ≤ ‖S - S'‖ * ‖x'‖ := (S - S').le_opNorm _
        _ ≤ δ * 1 := mul_le_mul (norm_tableStep_sub_le P 𝔗 hδ0 hδ _ _) hx' (norm_nonneg _) hδ0
        _ = δ := mul_one _
    rw [e1]
    calc ‖S (x - x') + (S - S') x'‖ ≤ ‖S (x - x')‖ + ‖(S - S') x'‖ := norm_add_le _ _
      _ ≤ (‖u - u'‖ + t * δ) + δ := add_le_add (e2.trans ih) e3
      _ = ‖u - u'‖ + ((t + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Lipschitz bound of readings**: `δ`-close unit key-space data have readings within
`‖u − u'‖ + ‖v − v'‖ + tδ` at level `t`. -/
theorem abs_readFn_sub_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) {u v u' v' : E}
    {M M' : TKey V d → E →L[ℝ] E} (hU : UnitData u v M) (hU' : UnitData u' v' M') {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ κ, ‖M κ - M' κ‖ ≤ δ) (t : ℕ) (w : Word d t) :
    |readFn P 𝔗 u v M t w - readFn P 𝔗 u' v' M' t w| ≤ ‖u - u'‖ + ‖v - v'‖ + t * δ := by
  unfold readFn
  set a := tableAgg P 𝔗 u (toTM M 𝔗.k) t w
  set a' := tableAgg P 𝔗 u' (toTM M' 𝔗.k) t w
  have ha : ‖a‖ ≤ 1 := (tableAgg_norm_le P 𝔗 (fun _ _ _ _ _ => hU.2.2 _) t w).trans hU.1
  have hdiff : ‖a - a'‖ ≤ ‖u - u'‖ + t * δ :=
    norm_tableAgg_sub_le P 𝔗 (fun _ _ _ _ _ => hU.2.2 _) (fun _ _ _ _ _ => hU'.2.2 _) hδ0
      (fun _ _ _ _ _ => hδ _) hU'.1 t w
  have e1 : ⟪v, a⟫ - ⟪v', a'⟫ = ⟪v - v', a⟫ + ⟪v', a - a'⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e1]
  calc |⟪v - v', a⟫ + ⟪v', a - a'⟫| ≤ |⟪v - v', a⟫| + |⟪v', a - a'⟫| := abs_add_le _ _
    _ ≤ ‖v - v'‖ * ‖a‖ + ‖v'‖ * ‖a - a'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖v - v'‖ * 1 + 1 * (‖u - u'‖ + t * δ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
          (mul_le_mul hU'.2.1 hdiff (norm_nonneg _) zero_le_one)
    _ = ‖u - u'‖ + ‖v - v'‖ + t * δ := by ring

end RatHelpers

/-- **The size of `LOT.repOfKeys` with the key sizes summed** (a copy of `LOT.size_repOfKeys_le`
with `∑ key sizes` in place of `size o`). -/
theorem size_repOfKeys_le' {V : Type} [DecidableEq V] (o : ObjRepT V d) (r : ℕ)
    (FA FL : TKey V d → Matrix (Fin r) (Fin r) ℚ) (FD : TKey V d → Fin r → ℚ)
    (uq vq : Fin r → ℚ) {β : ℕ}
    (hA : ∀ κ a b, sizeQ (FA κ a b) ≤ β ∧ sizeQ (FL κ a b) ≤ β) (hD : ∀ κ a, sizeQ (FD κ a) ≤ β)
    (hu : ∀ a, sizeQ (uq a) ≤ β) (hv : ∀ a, sizeQ (vq a) ≤ β) :
    (LOT.repOfKeys o r FA FL FD uq vq).size ≤ (o.ent.map fun e => e.1.size).sum +
      (o.ent.length + 1) * (r + 1) ^ 2 * (3 * β + 1) := by
  set m := o.ent.length
  have hent : ∀ κ : TKey V d, (⟨κ, FA κ, FL κ, FD κ⟩ : CEntry V d r).size ≤
      κ.size + (r * (r * (2 * β)) + r * β) := by
    intro κ
    show κ.size + ∑ i, ∑ j, (sizeQ (FA κ i j) + sizeQ (FL κ i j)) + ∑ i, sizeQ (FD κ i) ≤ _
    have h1 : ∑ i : Fin r, ∑ j : Fin r, (sizeQ (FA κ i j) + sizeQ (FL κ i j)) ≤
        r * (r * (2 * β)) := by
      calc ∑ i : Fin r, ∑ j : Fin r, (sizeQ (FA κ i j) + sizeQ (FL κ i j))
          ≤ ∑ _i : Fin r, ∑ _j : Fin r, 2 * β := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => by have := hA κ i j; omega
        _ = r * (r * (2 * β)) := by simp
    have h2 : ∑ i : Fin r, sizeQ (FD κ i) ≤ r * β := by
      calc ∑ i : Fin r, sizeQ (FD κ i) ≤ ∑ _i : Fin r, β := Finset.sum_le_sum fun i _ => hD κ i
        _ = r * β := by simp
    omega
  have hsum : ((o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).map
      CEntry.size).sum ≤ (o.ent.map fun e => e.1.size).sum + m * (r * (r * (2 * β)) + r * β) := by
    rw [List.map_map]
    have h1 : (o.ent.map (CEntry.size ∘ fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r))).sum
        ≤ (o.ent.map fun e => e.1.size + (r * (r * (2 * β)) + r * β)).sum :=
      List.sum_le_sum fun e _ => hent e.1
    have h2 : (o.ent.map fun e => e.1.size + (r * (r * (2 * β)) + r * β)).sum =
        (o.ent.map fun e => e.1.size).sum + m * (r * (r * (2 * β)) + r * β) := by
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have huv : ∑ i : Fin r, (sizeQ (uq i) + sizeQ (vq i)) ≤ r * (2 * β) := by
    calc ∑ i : Fin r, (sizeQ (uq i) + sizeQ (vq i)) ≤ ∑ _i : Fin r, 2 * β :=
          Finset.sum_le_sum fun i _ => by have := hu i; have := hv i; omega
      _ = r * (2 * β) := by simp
  show r + (o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).length +
      ((o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).map CEntry.size).sum +
      ∑ i, (sizeQ (uq i) + sizeQ (vq i)) ≤ _
  rw [List.length_map]
  have hbig : r + m + m * (r * (r * (2 * β)) + r * β) + r * (2 * β) ≤
      (m + 1) * (r + 1) ^ 2 * (3 * β + 1) := by
    have e1 : (m + 1) * (r + 1) ^ 2 * (3 * β + 1) =
        (m + 1) * (r + 1) ^ 2 * (3 * β) + (m + 1) * (r + 1) ^ 2 := by ring
    have h1 : r + m ≤ (m + 1) * (r + 1) ^ 2 := by
      have h0 : (m + 1) * (r + 1) ≤ (m + 1) * (r + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
      have h00 : r + m ≤ (m + 1) * (r + 1) := by ring_nf; omega
      omega
    have h2 : m * (r * (r * (2 * β)) + r * β) + r * (2 * β) ≤ (m + 1) * (r + 1) ^ 2 * (3 * β) := by
      nlinarith [Nat.zero_le (m * r * β), Nat.zero_le (r * β), Nat.zero_le (m * r * r * β)]
    omega
  omega

/-! ## RAT: certified rational rounding on the effective keys (proved) -/

/-- The evaluation of `LOT.repOfKeys` at level `t`, when every effective key is listed. -/
theorem eval_repOfKeys_eq {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (t : ℕ) (o : ObjRepT V d) (r : ℕ)
    (FA FL : TKey V d → Matrix (Fin r) (Fin r) ℚ) (FD : TKey V d → Fin r → ℚ) (uq vq : Fin r → ℚ)
    (hk : ∀ κ ∈ LOT.effKeys P 𝔗 t, ∃ i : Fin o.ent.length, (o.ent.get i).1 = κ)
    (w : Word d t) :
    (LOT.repOfKeys o r FA FL FD uq vq).eval P 𝔗 t w =
      readFn P 𝔗 (ratVec uq) (ratVec vq) (fun κ => ratOp (FA κ)) t w := by
  refine LOT.readFn_congr P 𝔗 _ _ (fun κ hκ => ?_) le_rfl w
  obtain ⟨i, hi⟩ := hk κ hκ
  have h1 := LOT.mat_repOfKeys o r FA FL FD uq vq i
  rw [hi] at h1
  show ratOp ((LOT.repOfKeys o r FA FL FD uq vq).mat κ) = ratOp (FA κ)
  exact congrArg ratOp h1

/-- Reindexing and dilation do not change the reading (B3's intertwining, for readings). -/
theorem readFn_dil {V : Type} [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (e : LOT.DilIdx ι ≃ Fin r)
    (A X : TKey V d → Matrix ι ι ℚ) (xu xv : ι → ℚ) :
    readFn P 𝔗 (ratVec (LOT.reV e (LOT.dilVec xu))) (ratVec (LOT.reV e (LOT.dilVec xv)))
        (fun κ => ratOp (LOT.reM e (LOT.dilMat (A κ) (X κ)))) =
      readFn P 𝔗 (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (A κ)) := by
  have h1 : readFn P 𝔗 (ratVec (LOT.reV e (LOT.dilVec xu))) (ratVec (LOT.reV e (LOT.dilVec xv)))
        (fun κ => ratOp (LOT.reM e (LOT.dilMat (A κ) (X κ)))) =
      readFn P 𝔗 (LOT.ratVecI (LOT.dilVec xu)) (LOT.ratVecI (LOT.dilVec xv))
        (fun κ => LOT.ratOpI (LOT.dilMat (A κ) (X κ))) :=
    readFn_intertwine (E := EuclideanSpace ℝ (LOT.DilIdx ι)) (E' := EuclideanSpace ℝ (Fin r))
      P 𝔗 (LOT.pullE e) (M := fun κ => LOT.ratOpI (LOT.dilMat (A κ) (X κ)))
      (M' := fun κ => ratOp (LOT.reM e (LOT.dilMat (A κ) (X κ))))
      (fun κ => LOT.pullE_comm e (LOT.dilMat (A κ) (X κ)))
      (LOT.pullE_vec e (LOT.dilVec xu)) (LOT.inner_reV e (LOT.dilVec xv))
  have h2 : readFn P 𝔗 (LOT.ratVecI (LOT.dilVec xu)) (LOT.ratVecI (LOT.dilVec xv))
        (fun κ => LOT.ratOpI (LOT.dilMat (A κ) (X κ))) =
      readFn P 𝔗 (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (A κ)) :=
    readFn_intertwine (E := EuclideanSpace ℝ ι) (E' := EuclideanSpace ℝ (LOT.DilIdx ι))
      P 𝔗 LOT.dilProj (M := fun κ => LOT.ratOpI (A κ))
      (M' := fun κ => LOT.ratOpI (LOT.dilMat (A κ) (X κ)))
      (fun κ => LOT.dilProj_comm (A κ) (X κ)) (LOT.dilProj_vec xu) (LOT.inner_dilVec xv)
  exact h1.trans h2

/-- RAT over an arbitrary finite index type (the proof; `exists_ratRep_read` is the case
`ι = Fin D`). -/
theorem exists_ratRep_read_gen (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {u v : EuclideanSpace ℝ ι}
    {M : TKey V d → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hU : UnitData u v M) {K : ℕ} (hK : 1 ≤ K) :
    ∃ c : CPRepT V d, c.Admissible ∧
      (P.toTree hd).levelNormSq (readFn P 𝔗 u v M - c.eval P 𝔗) t ≤ (((t : ℝ) + 2) / K) ^ 2 ∧
      c.size ≤ ∑ κ ∈ LOT.effKeys P 𝔗 t, κ.size +
        ((LOT.effKeys P 𝔗 t).card + 1) *
          (Fintype.card ι + (Fintype.card ι + Fintype.card ι * Fintype.card ι) + 1) ^ 2 *
            (3 * LOT.bitB (Fintype.card ι) K + 1) := by
  classical
  choose A X hdd hAT hA1 hsz hszD using fun κ => LOT.exists_certDil (M κ) (hU.2.2 κ) hK
  obtain ⟨xu, hxu2, hxu, hszu⟩ := LOT.exists_vecRound u hU.1 hK
  obtain ⟨xv, hxv2, hxv, hszv⟩ := LOT.exists_vecRound v hU.2.1 hK
  let e := Fintype.equivFin (LOT.DilIdx ι)
  let o : ObjRepT V d := ⟨0, (LOT.effKeys P 𝔗 t).toList.map fun κ => (κ, 0), Fin.elim0, Fin.elim0⟩
  let FA : TKey V d → Matrix (Fin (Fintype.card (LOT.DilIdx ι)))
      (Fin (Fintype.card (LOT.DilIdx ι))) ℚ := fun κ => LOT.reM e (LOT.dilMat (A κ) (X κ))
  let c := LOT.repOfKeys o (Fintype.card (LOT.DilIdx ι)) FA
    (fun κ => LOT.reM e (LOT.dilL (LOT.dilQ (A κ) (X κ))))
    (fun κ => LOT.dilD (LOT.dilQ (A κ) (X κ)) ∘ e.symm)
    (LOT.reV e (LOT.dilVec xu)) (LOT.reV e (LOT.dilVec xv))
  have hβ := LOT.two_le_bitB (Fintype.card ι) K
  have hvec : ∀ x : ι → ℚ, (∀ i, sizeQ (x i) ≤ LOT.bitB (Fintype.card ι) K) →
      ∀ a, sizeQ (LOT.reV e (LOT.dilVec x) a) ≤ LOT.bitB (Fintype.card ι) K := by
    intro x hx a
    rw [LOT.reV_apply]
    rcases e.symm a with i | b
    · exact hx i
    · show sizeQ 0 ≤ _
      rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
  refine ⟨c, ?_, ?_, ?_⟩
  · refine LOT.admissible_repOfKeys _ _ _ _ _ _ _ ?_ ?_ fun κ => LOT.contrCert_reM e
      (LOT.contrCertI_dil _ _ (hdd κ))
    · rw [LOT.sum_sq_reV, LOT.sum_sq_dilVec]; exact hxu2
    · rw [LOT.sum_sq_reV, LOT.sum_sq_dilVec]; exact hxv2
  · -- the reading of `c` at level `t` is that of the rounded data
    have hk : ∀ κ ∈ LOT.effKeys P 𝔗 t, ∃ i : Fin o.ent.length, (o.ent.get i).1 = κ := by
      intro κ hκ
      have hmem : (κ, (0 : Matrix (Fin 0) (Fin 0) ℚ)) ∈ o.ent :=
        List.mem_map.2 ⟨κ, Finset.mem_toList.2 hκ, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      exact ⟨i, by rw [hi]⟩
    have hc : ∀ w : Word d t, c.eval P 𝔗 t w =
        readFn P 𝔗 (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (A κ)) t w := by
      intro w
      have e1 := eval_repOfKeys_eq P 𝔗 t o (Fintype.card (LOT.DilIdx ι)) FA
        (fun κ => LOT.reM e (LOT.dilL (LOT.dilQ (A κ) (X κ))))
        (fun κ => LOT.dilD (LOT.dilQ (A κ) (X κ)) ∘ e.symm)
        (LOT.reV e (LOT.dilVec xu)) (LOT.reV e (LOT.dilVec xv)) hk w
      have e2 := congrFun (congrFun (readFn_dil P 𝔗 e A X xu xv) t) w
      exact e1.trans e2
    have hU' : UnitData (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (A κ)) :=
      ⟨LOT.norm_ratVecI_le_one hxu2, LOT.norm_ratVecI_le_one hxv2, hA1⟩
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    refine AH.levelNormSq_le_sq_of_abs_le (P.toTree hd) _ t fun w => ?_
    simp only [Pi.sub_apply]
    rw [hc w]
    refine (abs_readFn_sub_le P 𝔗 hU hU' (by positivity) hAT t w).trans ?_
    have e1 : ((t : ℝ) + 2) / K = 1 / K + 1 / K + t * (1 / K) := by ring
    rw [e1]
    have := hxu; have := hxv
    linarith
  · -- the size
    have hs := size_repOfKeys_le' o (Fintype.card (LOT.DilIdx ι)) FA
      (fun κ => LOT.reM e (LOT.dilL (LOT.dilQ (A κ) (X κ))))
      (fun κ => LOT.dilD (LOT.dilQ (A κ) (X κ)) ∘ e.symm)
      (LOT.reV e (LOT.dilVec xu)) (LOT.reV e (LOT.dilVec xv))
      (β := LOT.bitB (Fintype.card ι) K)
      (fun κ a b => hsz κ (e.symm a) (e.symm b))
      (fun κ a => by rw [Function.comp_apply]; exact hszD κ (e.symm a))
      (hvec xu hszu) (hvec xv hszv)
    have hkeys : (o.ent.map fun e => e.1.size).sum = ∑ κ ∈ LOT.effKeys P 𝔗 t, κ.size := by
      show (((LOT.effKeys P 𝔗 t).toList.map fun κ => (κ, (0 : Matrix (Fin 0) (Fin 0) ℚ))).map
        fun e => e.1.size).sum = _
      rw [List.map_map]
      exact Finset.sum_map_toList _ _
    have hlen : o.ent.length = (LOT.effKeys P 𝔗 t).card := by
      show ((LOT.effKeys P 𝔗 t).toList.map _).length = _
      rw [List.length_map, Finset.length_toList]
    refine hs.trans (le_of_eq ?_)
    rw [hkeys, hlen, LOT.card_dilIdx]

/-- **RAT — rational rounding of real unit data, one entry per effective key** (integration.md §5:
"approximating the isometries by rational contractions to inverse polynomial accuracy … Round all
small resulting cores and endpoints, shrinking by the sum of the possible rounding errors in
operator norm to preserve contractivity. Telescoping on each word allows `η/2` total error with a
number of bits depending polynomially only on the output dimensions, length and `1/η`.").

For real unit data on `EuclideanSpace ℝ (Fin D)` and `K ≥ 1` there is an admissible rational
product whose level-`t` reading is within `(t+2)/K` of the given one in the live norm, listing one
certified entry per effective key of level `t`, with
`size ≤ ∑_{κ ∈ effKeys} size κ + (|effKeys| + 1)(D + D + D² + 1)²(3 bitB D K + 1)`.

Proof plan: `LOT.exists_certDil` per key and `LOT.exists_vecRound` for the endpoints (as in
`LOT.exists_ratRep_close`), entries listed from `(LOT.effKeys P 𝔗 t).toList` (as in
`LOT.repOfKeys`, `LOT.size_repOfKeys_le`); the readings agree on the effective keys
(`LOT.readFn_congr`) and through the dilation and reindexing (`readFn_intertwine` with
`LOT.dilProj`, `LOT.pullE`); the Lipschitz bound of `tableAgg` in the data (`‖M − M'‖ ≤ 1/K` per
key, contractions) gives `|Δ| ≤ (t+2)/K` per word, and `levelNormSq_le_sq_of_abs_le`. -/
theorem exists_ratRep_read (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t D : ℕ) {u v : EuclideanSpace ℝ (Fin D)}
    {M : TKey V d → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)}
    (hU : UnitData u v M) {K : ℕ} (hK : 1 ≤ K) :
    ∃ c : CPRepT V d, c.Admissible ∧
      (P.toTree hd).levelNormSq (readFn P 𝔗 u v M - c.eval P 𝔗) t ≤ (((t : ℝ) + 2) / K) ^ 2 ∧
      c.size ≤ ∑ κ ∈ LOT.effKeys P 𝔗 t, κ.size +
        ((LOT.effKeys P 𝔗 t).card + 1) * (D + (D + D * D) + 1) ^ 2 * (3 * LOT.bitB D K + 1) := by
  have h := exists_ratRep_read_gen hd P 𝔗 t hU hK
  simp only [Fintype.card_fin] at h
  exact h

/-! ## KEYS: the size of an effective key (proved) -/

/-- **KEYS (proved).**  An effective key of level `t` has size `≤ t + tabW + 1` for every table
bound (its time is `< t`; its reports have total length `≤ k·mm`, and `k·mm < 2^{K mm} ≤ tabW` as
soon as some support is nonempty; reuses `I4.size_le_of_mem_keysAt`). -/
theorem size_le_of_mem_effKeys {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) {t : ℕ} {κ : TKey V d}
    (hκ : κ ∈ LOT.effKeys P 𝔗 t) : κ.size ≤ t + tabW d K Ns mm B + 1 := by
  obtain ⟨hj, -, o, ho, hL⟩ := LOT.mem_effKeys.1 hκ
  have hmem : κ ∈ I4.keysAt P 𝔗 κ.1 := by
    simp only [I4.keysAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨((κ.2.1, κ.2.2.1), κ.2.2.2.1), o, ho, ?_⟩
    obtain ⟨j, p, c, ℓ, L⟩ := κ
    simp only at hL ⊢
    simp only [I4.keyOf, hL]
  have := I4.size_le_of_mem_keysAt P 𝔗 hTB hmem
  omega

/-! ## Size arithmetic for SINGLE (proved) -/

/-- **The size arithmetic of SINGLE** (proved): with `X ≥ 2`, `D ≤ X^a`, `K₀ ≤ X³`, at most
`X^{e+3}` effective keys and key sizes summing to `≤ L·X`, the RAT size bound is `≤ X^{e+9a+40}`.
(`Nat.size x ≤ x` is used for the bit bound `bitB`; crude but polynomial.) -/
theorem single_size_arith {X a e L D K₀ ks : ℕ} (hX : 2 ≤ X) (hD : D ≤ X ^ a) (hK : K₀ ≤ X ^ 3)
    (hL : L ≤ X ^ (e + 3)) (hks : ks ≤ L * X) :
    ks + (L + 1) * (D + (D + D * D) + 1) ^ 2 * (3 * LOT.bitB D K₀ + 1) ≤
      X ^ (e + 9 * a + 40) := by
  have hp : ∀ i, 1 ≤ X ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  have h2 : ∀ i, 2 * X ^ i ≤ X ^ (i + 1) := fun i => by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ hX |>.trans_eq' (by ring)
  have mono : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => Nat.pow_le_pow_right (by omega) h
  have hs : ∀ x : ℕ, Nat.size x ≤ x := fun x => Nat.size_le.2 Nat.lt_two_pow_self
  have hD1 : D + 1 ≤ X ^ (a + 1) := by have := hp a; have := h2 a; omega
  have h8 : 8 ≤ X ^ 3 := (show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_left hX 3
  have hG : LOT.gridN D K₀ ≤ X ^ (2 * a + 8) := by
    unfold LOT.gridN
    calc 8 * (D + 1) ^ 2 * K₀ ≤ X ^ 3 * (X ^ (a + 1)) ^ 2 * X ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h8 (Nat.pow_le_pow_left hD1 2)) hK
      _ = X ^ (2 * a + 8) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  generalize hGdef : LOT.gridN D K₀ = G at hG
  have hG2 : G ^ 2 ≤ X ^ (4 * a + 16) := by
    calc G ^ 2 ≤ (X ^ (2 * a + 8)) ^ 2 := Nat.pow_le_pow_left hG 2
      _ = X ^ (4 * a + 16) := by rw [← pow_mul]; congr 1; ring
  have h2D : 2 * D + 2 ≤ X ^ (a + 2) := by
    have := h2 (a + 1); rw [show a + 1 + 1 = a + 2 by ring] at this; omega
  have hmul : ∀ {x y i j : ℕ}, x ≤ X ^ i → y ≤ X ^ j → x * y ≤ X ^ (i + j) := fun hx hy =>
    (Nat.mul_le_mul hx hy).trans_eq (pow_add _ _ _).symm
  have hA : (2 * D + 2) * G ^ 2 ≤ X ^ (5 * a + 18) :=
    (hmul h2D hG2).trans (mono (by omega))
  have hB : 2 * G ^ 2 ≤ X ^ (5 * a + 18) := by
    have := h2 (4 * a + 16)
    exact (Nat.mul_le_mul_left 2 hG2).trans (this.trans (mono (by omega)))
  have hC2 : 2 ≤ X ^ (5 * a + 18) := by
    have e1 := h2 (5 * a + 17); have := hp (5 * a + 17)
    rw [show 5 * a + 17 + 1 = 5 * a + 18 by ring] at e1; omega
  have hβ : LOT.bitB D K₀ ≤ 3 * X ^ (5 * a + 18) := by
    have e1 : LOT.bitB D K₀ = Nat.size ((2 * D + 2) * G ^ 2) + Nat.size (2 * G ^ 2) + 2 := by
      unfold LOT.bitB LOT.bitBN; rw [← hGdef]
    rw [e1]
    have := hs ((2 * D + 2) * G ^ 2); have := hs (2 * G ^ 2)
    omega
  have hβ' : 3 * LOT.bitB D K₀ + 1 ≤ X ^ (5 * a + 22) := by
    have e1 := h2 (5 * a + 18); have e2 := h2 (5 * a + 19); have e3 := h2 (5 * a + 20)
    have e4 := h2 (5 * a + 21)
    rw [show 5 * a + 18 + 1 = 5 * a + 19 by ring] at e1
    rw [show 5 * a + 19 + 1 = 5 * a + 20 by ring] at e2
    rw [show 5 * a + 20 + 1 = 5 * a + 21 by ring] at e3
    rw [show 5 * a + 21 + 1 = 5 * a + 22 by ring] at e4
    have := hp (5 * a + 18)
    omega
  have hW : D + (D + D * D) + 1 ≤ X ^ (2 * a + 3) := by
    have e1 : D + (D + D * D) + 1 ≤ 2 * ((D + 1) * (D + 1)) := by nlinarith
    have e2 : (D + 1) * (D + 1) ≤ X ^ (2 * a + 2) := (hmul hD1 hD1).trans (mono (by omega))
    have e3 := h2 (2 * a + 2)
    rw [show 2 * a + 2 + 1 = 2 * a + 3 by ring] at e3
    omega
  have hW2 : (D + (D + D * D) + 1) ^ 2 ≤ X ^ (4 * a + 6) := by
    calc (D + (D + D * D) + 1) ^ 2 ≤ (X ^ (2 * a + 3)) ^ 2 := Nat.pow_le_pow_left hW 2
      _ = X ^ (4 * a + 6) := by rw [← pow_mul]; congr 1; ring
  have hL1 : L + 1 ≤ X ^ (e + 4) := by
    have e1 := h2 (e + 3); have := hp (e + 3)
    rw [show e + 3 + 1 = e + 4 by ring] at e1; omega
  have hks' : ks ≤ X ^ (e + 4) := by
    have := hmul hL (le_of_eq (pow_one X).symm)
    exact hks.trans (this.trans (mono (by omega)))
  have hmain : (L + 1) * (D + (D + D * D) + 1) ^ 2 * (3 * LOT.bitB D K₀ + 1) ≤
      X ^ (e + 9 * a + 32) :=
    (hmul (hmul hL1 hW2) hβ').trans (mono (by omega))
  have e5 := h2 (e + 9 * a + 32)
  have e6 : X ^ (e + 4) ≤ X ^ (e + 9 * a + 32) := mono (by omega)
  have e7 : X ^ (e + 9 * a + 32 + 1) ≤ X ^ (e + 9 * a + 40) := mono (by omega)
  omega

/-! ## SINGLE: compression of one product to an admissible rational product (from REAL, RAT) -/

/-- **SINGLE — compression of one product** (integration.md §5, the compression assertion for one
product, with the rational output and its size).  For all table constants there is `C` such that
for every table with these constants, level `t`, rational `η > 0` and every product with rational
contraction matrices and real unit endpoints (any width), there is an admissible rational product
within `η` in the level-`t` live norm of size `≤ (n + tabW + t + ⌈1/η⌉ + 2)^C` for every table
bound.  Proved from REAL (at `min 1 (η/2)`), RAT (at `K = 2(t+2)⌈1/η⌉`), KEYS and
`LOT.card_effKeys_le_tabW`. -/
theorem compress_single (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (t : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
      ∀ (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ),
        (∀ κ, IsContrQ (A κ)) → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ∃ c : CPRepT V d, c.Admissible ∧
          (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
            c.size ≤ (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
          (P.toTree hd).levelNormSq
            (readFn P 𝔗 u v (fun κ => ratOp (A κ)) - c.eval P 𝔗) t ≤ (η : ℝ) ^ 2 := by
  obtain ⟨C₁, hR⟩ := compress_real hd a CJ k₀ ha hCJ
  refine ⟨(d + 2) * Fintype.card (Letter d) + 9 * (3 * C₁) + 40,
    fun V _ _ P 𝔗 t η hη htc r u v A hA hu hv => ?_⟩
  set n := Fintype.card V with hn
  set c₀ := ⌈η⁻¹⌉₊ with hc₀
  have hc₀1 : 1 ≤ c₀ := Nat.one_le_iff_ne_zero.2 (by
    rw [hc₀, Ne, Nat.ceil_eq_zero, not_le]; exact inv_pos.2 hη)
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  have hc₀r : (η : ℝ)⁻¹ ≤ c₀ := by
    have : (η⁻¹ : ℚ) ≤ c₀ := Nat.le_ceil _
    exact_mod_cast this
  set η' : ℝ := min 1 ((η : ℝ) / 2) with hη'
  have hη'0 : 0 < η' := lt_min one_pos (by positivity)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'2 : η' ≤ (η : ℝ) / 2 := min_le_right _ _
  have hinv : η'⁻¹ ≤ 2 * (c₀ : ℝ) := by
    rcases le_total 1 ((η : ℝ) / 2) with h | h
    · rw [hη', min_eq_left h, inv_one]
      have : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀1
      linarith
    · rw [hη', min_eq_right h, inv_div]
      calc 2 / (η : ℝ) = 2 * (η : ℝ)⁻¹ := by ring
        _ ≤ 2 * c₀ := by linarith
  obtain ⟨D, u', v', M', hU', hD, herr1⟩ := hR V P 𝔗 htc t η' hη'0 hη'1 r u v A hA hu hv
  set K₀ := 2 * (t + 2) * c₀ with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    rw [hK₀]; have : 1 ≤ 2 * (t + 2) := by omega
    nlinarith
  obtain ⟨c, hc, herr2, hsz⟩ := exists_ratRep_read hd P 𝔗 t D hU' hK₀1
  refine ⟨c, hc, fun K Ns mm B hTB => ?_, ?_⟩
  · -- the size
    set W := tabW d K Ns mm B with hW
    set X := n + W + t + c₀ + 2 with hX
    have hX2 : 2 ≤ X := by omega
    have hDX : D ≤ X ^ (3 * C₁) := by
      have h1 : ((n : ℝ) + t + 2) / η' ≤ (X : ℝ) ^ 3 := by
        have hntX : (n : ℝ) + t + 2 ≤ X := by
          rw [hX]; push_cast; linarith [(Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀),
            (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
        have hcX : 2 * (c₀ : ℝ) ≤ (X : ℝ) ^ 2 := by
          have e1 : (c₀ : ℝ) ≤ X := by
            rw [hX]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),
              (Nat.cast_nonneg W : (0 : ℝ) ≤ W), (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
          have e2 : (2 : ℝ) ≤ X := by exact_mod_cast hX2
          nlinarith
        have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
        calc ((n : ℝ) + t + 2) / η' = ((n : ℝ) + t + 2) * η'⁻¹ := div_eq_mul_inv _ _
          _ ≤ (X : ℝ) * (2 * (c₀ : ℝ)) := mul_le_mul hntX hinv (by positivity) hX0
          _ ≤ (X : ℝ) * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hcX hX0
          _ = (X : ℝ) ^ 3 := by ring
      have h2 : (D : ℝ) ≤ ((X : ℝ) ^ 3) ^ C₁ :=
        hD.trans (pow_le_pow_left₀ (by positivity) h1 C₁)
      have h3 : (D : ℝ) ≤ ((X ^ (3 * C₁) : ℕ) : ℝ) := by
        push_cast; rw [pow_mul]; exact h2
      exact_mod_cast h3
    have hKX : K₀ ≤ X ^ 3 := by
      rw [hK₀]
      calc 2 * (t + 2) * c₀ ≤ X * X * X :=
            Nat.mul_le_mul (Nat.mul_le_mul hX2 (by omega)) (by omega)
        _ = X ^ 3 := by ring
    set cdc := (d + 2) * Fintype.card (Letter d) with hcdc
    have hLX : (LOT.effKeys P 𝔗 t).card ≤ X ^ (cdc + 3) := by
      have h1 := LOT.card_effKeys_le_tabW P 𝔗 hTB t
      have hS : P.S.card ≤ X := (Finset.card_le_univ P.S).trans (by omega)
      have hc : cdc ≤ X ^ cdc :=
        (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX2 cdc)
      calc (LOT.effKeys P 𝔗 t).card
          ≤ t * ((P.S.card * (d + 2)) * (Fintype.card (Letter d) * (W + 1))) := h1
        _ = (t * P.S.card * (W + 1)) * cdc := by rw [hcdc]; ring
        _ ≤ (X * X * X) * X ^ cdc :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hS) (by omega)) hc
        _ = X ^ (cdc + 3) := by ring
    have hks : ∑ κ ∈ LOT.effKeys P 𝔗 t, κ.size ≤ (LOT.effKeys P 𝔗 t).card * X := by
      calc ∑ κ ∈ LOT.effKeys P 𝔗 t, κ.size ≤ ∑ _κ ∈ LOT.effKeys P 𝔗 t, X :=
            Finset.sum_le_sum fun κ hκ => (size_le_of_mem_effKeys P 𝔗 hTB hκ).trans (by omega)
        _ = (LOT.effKeys P 𝔗 t).card * X := by rw [Finset.sum_const, smul_eq_mul]
    exact hsz.trans (single_size_arith hX2 hDX hKX hLX hks)
  · -- the error
    set f := readFn P 𝔗 u v (fun κ => ratOp (A κ))
    set g := readFn P 𝔗 u' v' M'
    set h := c.eval P 𝔗
    set T := P.toTree hd
    have hsplit : f - h = (f - g) + (g - h) := by abel
    have e1 : Real.sqrt (T.levelNormSq (f - g) t) ≤ (η : ℝ) / 2 := by
      have := Real.sqrt_le_sqrt herr1
      rw [Real.sqrt_sq hη'0.le] at this
      exact this.trans hη'2
    have e2 : Real.sqrt (T.levelNormSq (g - h) t) ≤ (η : ℝ) / 2 := by
      have := Real.sqrt_le_sqrt herr2
      have hK0 : (0 : ℝ) < K₀ := by exact_mod_cast hK₀1
      rw [Real.sqrt_sq (by positivity)] at this
      refine this.trans ?_
      have hK : (K₀ : ℝ) = 2 * ((t : ℝ) + 2) * c₀ := by rw [hK₀]; push_cast; ring
      rw [hK, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ (η : ℝ) * c₀ := by
        calc (1 : ℝ) = (η : ℝ) * (η : ℝ)⁻¹ := (mul_inv_cancel₀ hηr.ne').symm
          _ ≤ (η : ℝ) * c₀ := mul_le_mul_of_nonneg_left hc₀r hηr.le
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      nlinarith
    have e3 : Real.sqrt (T.levelNormSq (f - h) t) ≤ (η : ℝ) := by
      rw [hsplit]
      calc Real.sqrt (T.levelNormSq ((f - g) + (g - h)) t)
          ≤ Real.sqrt (T.levelNormSq (f - g) t) + Real.sqrt (T.levelNormSq (g - h) t) :=
            AH.levelNorm_add_le T _ _ t
        _ ≤ (η : ℝ) / 2 + (η : ℝ) / 2 := add_le_add e1 e2
        _ = η := by ring
    have h0 : 0 ≤ T.levelNormSq (f - h) t := AH.levelNormSq_nonneg' T _ t
    calc T.levelNormSq (f - h) t = Real.sqrt (T.levelNormSq (f - h) t) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ (η : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) e3 2

/-! ## EXIST and the target (proved from the nodes) -/

theorem size_single_one {V : Type} [DecidableEq V] (c : CPRepT V d) :
    (MixRepT.single 1 c).size = 3 + c.size := by
  show 1 + ∑ _i : Fin 1, (sizeQ (1 : ℚ) + c.size) = 3 + c.size
  simp only [Finset.univ_unique, Finset.sum_singleton, CriticalCounting.Ising.Cost.sizeQ_one]
  omega

theorem eval_single_one {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (c : CPRepT V d) : (MixRepT.single 1 c).eval P 𝔗 = c.eval P 𝔗 := by
  rw [MixRepT.eval_single]
  simp

theorem three_add_le_pow {X C : ℕ} (hX : 2 ≤ X) {y : ℕ} (hy : y ≤ X ^ C) : 3 + y ≤ X ^ (C + 2) := by
  have h1 : 1 ≤ X ^ C := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ X ^ 2 := by nlinarith
  calc 3 + y ≤ 3 * X ^ C + X ^ C := by omega
    _ = 4 * X ^ C := by ring
    _ ≤ X ^ 2 * X ^ C := Nat.mul_le_mul_right _ h4
    _ = X ^ (C + 2) := by ring

/-- **EXIST (proved from MIX and SINGLE)**: the existence form of `CompressSpecT`; the output is the
single product of SINGLE with coefficient `1`. -/
theorem compressExists_holds (hd : 2 ≤ d) : CompressExists hd := by
  intro a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := compress_single hd a CJ k₀ ha hCJ
  refine ⟨C + 2, fun V _ _ P 𝔗 t m η hη htc hm hg => ?_⟩
  obtain ⟨r, u, v, A, hA, hu, hv, hev⟩ := exists_dsum m hm hg
  obtain ⟨c, hc, hsz, herr⟩ := hC V P 𝔗 t η hη htc r u v A hA hu hv
  refine ⟨MixRepT.single 1 c, ⟨MixRepT.single_admissible 1 hc, ?_, ?_⟩, fun K Ns mm B hTB => ?_⟩
  · rw [MixRepT.gauge_single]; norm_num
  · rw [eval_single_one, ← hev P 𝔗]; exact herr
  · rw [size_single_one]
    exact three_add_le_pow (by omega) (hsz K Ns mm B hTB)

/-- **TARGET (SPEC-COMPRESS): `CompressSpecT` is satisfiable** (by `compressMin hd`). -/
theorem exists_compressSpecT (hd : 2 ≤ d) : ∃ compress : CompressProcT d, CompressSpecT hd compress :=
  exists_compressSpecT_of_exists (compressExists_holds hd)

end I5

end CritFPTAS
