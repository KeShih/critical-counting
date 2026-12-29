import CritFPTAS.SCClkRowsRd
import CritFPTAS.SCTransportN_v0_bundle_node
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# scclkrows plan v2, node `rdn_c14d` [C14-D]: (C14) for the difference `B_rR^l_r − R^o_r`

Round-2 prover, 2026-12-23. Frozen statement: `RdC14dNode` (`SCClkRowsRd.lean` §N, plan v2,
sha256 `6f864e4a…b59b6`); prover signature `frozen/scclkrows/plan2/PlanSigs2.lean` (`rdn_c14d`).

Source (clocks.md §5): "Now `‖R_t^o − R_t^l‖ ≤ Ct^{-α}`, `‖R_t^l‖ ≤ C/t`, `‖B_t − I‖ ≤ Ct^{1−α}`.
The first two estimates sum the single-length bounds and the last follows from the ordered
integral. The difference `B_tR_t^l − R_t^o` therefore has operator norm at most `Ct^{-α}`, which is
square integrable."

## Proof (all operator norms are the `ℓ²` operator norm of Mathlib, `Matrix.Norms.L2Operator`)

At the experiment `M = rdM G T b δ j` (grid spacing `h = δ/(j+1)`, grid times `t_k = kh` exactly,
`rdn_c14d_gridT_eq`) and a record `r` of length `k ≤ j` with available set `S = avail(annSet r)`:

* **single lengths** (`rdn_c14d_iw_norm`): `‖IW_l‖ ≤ √(2 C_I e^{-c_I min(t_k,1) l})` for the
  restricted fixed-length interior kernel `IW_l = rdIntRowT G d κ_r l` (`κ_r = rdKappa …`), from
  `intW_sq_le` (row action against `G_l`) and the column sums `Σ_x G_l(x,z) ≤ (d+1)/d ≤ 2`;
* **entries** (the (C10) layer `rd_R_paths_le`, `rd_abs_A_le_At`; the ordered-path formula
  `SCGen.op_cov` at the posterior, `rdn_c14d_postCov_eq`): `|A_r| ≤ C_A Σ_{l ≤ cutL} IW_l`,
  `|R^l_r| ≤ C_R Σ_{l > cutL} IW_l` and, since `R^s_r(x,x) = R_r(x,x)` (the only path `x → x` is
  the empty one, `rdn_c14d_opaths_self`), `|R^l_r − R^o_r| ≤ C_R Σ_{l ≤ cutL} IW_l`;
* **norms**: `‖A_r‖, ‖R^l_r − R^o_r‖ ≤ C (cutL+1) ≤ 2C t_{k+1}^{-α}`; `‖R^l_r‖ ≤ C/t_k` for
  `k ≥ 1` (geometric sum); `‖B_r − I‖ ≤ ∏_{i<k}(1+ε‖A_i‖) − 1 ≤ e^u − 1 ≤ u e^u`,
  `u ≤ C t_k^{1−α}` (`SCClock.riemann_rpow`);
* hence `‖B_rR^l_r − R^o_r‖ ≤ ‖B_r − I‖‖R^l_r‖ + ‖R^l_r − R^o_r‖ ≤ C₃ t_{k+1}^{-α}`, the column
  action `Σ_z(Σ_x X(x,z)f(x))² ≤ ‖X‖²‖f‖²`, `Σ_r P(r) = 1` and
  `Σ_{k≤j} ε t_{k+1}^{-2α} ≤ δ^{1−2α}/(1−2α)` (`SCClock.riemann_rpow`, `2α < 1`).

The statement holds for every `α ≤ 1/4`, `δ ∈ (0,1]`, with `j₀ = 0`; it does not use the support
condition on `f`, the liveness premise or the positivity of `b` on `T`, and of the three
`may_assume` inputs only `intW_sq_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator

/-! ## §1. The `ℓ²` operator norm of a matrix: actions, transposes, entrywise domination -/

section opnorm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The row action: `Σ_x (Σ_z X(x,z) g(z))² ≤ ‖X‖² Σ_z g(z)²`. -/
theorem rdn_c14d_act_le (X : Matrix V V ℝ) (g : V → ℝ) :
    ∑ x, (∑ z, X x z * g z) ^ 2 ≤ ‖X‖ ^ 2 * ∑ z, g z ^ 2 := by
  set e := WithLp.toLp 2 g
  have h := (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X).le_opNorm e
  rw [← Matrix.cstar_norm_def] at h
  have h0 : 0 ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X e‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq] at h2
  simpa [e, Matrix.mulVec, dotProduct] using h2

/-- A bound on the row action bounds the operator norm. -/
theorem rdn_c14d_norm_le_of_act (X : Matrix V V ℝ) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ g : V → ℝ, ∑ x, (∑ z, X x z * g z) ^ 2 ≤ N ^ 2 * ∑ z, g z ^ 2) : ‖X‖ ≤ N := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hN fun e => ?_
  have h1 := h (WithLp.ofLp e)
  have hsq : ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X e‖ ^ 2 ≤ (N * ‖e‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.mulVec, dotProduct] using h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq

theorem rdn_c14d_norm_transpose (X : Matrix V V ℝ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose X

/-- The column action (the form of (C14)): `Σ_z (Σ_x X(x,z) f(x))² ≤ ‖X‖² Σ_x f(x)²`. -/
theorem rdn_c14d_col_le (X : Matrix V V ℝ) (f : V → ℝ) :
    ∑ z, (∑ x, X x z * f x) ^ 2 ≤ ‖X‖ ^ 2 * ∑ x, f x ^ 2 := by
  have h := rdn_c14d_act_le Xᵀ f
  rw [rdn_c14d_norm_transpose] at h
  simpa [Matrix.transpose_apply] using h

/-- Entrywise domination by a (nonnegative) majorant bounds the operator norm. -/
theorem rdn_c14d_norm_le_of_dom (X K : Matrix V V ℝ) (h : ∀ x z, |X x z| ≤ K x z) :
    ‖X‖ ≤ ‖K‖ := by
  refine rdn_c14d_norm_le_of_act X (norm_nonneg _) fun g => ?_
  refine le_trans ?_ ((rdn_c14d_act_le K (fun z => |g z|)).trans (le_of_eq (by simp [sq_abs])))
  refine sum_le_sum fun x _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h x z) (abs_nonneg _)

theorem rdn_c14d_norm_one_le : ‖(1 : Matrix V V ℝ)‖ ≤ 1 := by
  refine rdn_c14d_norm_le_of_act _ zero_le_one fun g => ?_
  simp [Matrix.one_apply]

/-- The norm of a nonnegative combination of matrices. -/
theorem rdn_c14d_norm_smul_sum {ι : Type*} (c : ℝ) (hc : 0 ≤ c) (s : Finset ι)
    (K : ι → Matrix V V ℝ) : ‖c • ∑ i ∈ s, K i‖ ≤ c * ∑ i ∈ s, ‖K i‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc

theorem rdn_c14d_smul_sum_apply {ι : Type*} (c : ℝ) (s : Finset ι) (K : ι → Matrix V V ℝ)
    (x z : V) : (c • ∑ i ∈ s, K i) x z = c * ∑ i ∈ s, K i x z := by
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- **The ordered product `B_r`** (clocks.md §5 "`‖B_t − I‖ ≤ Ct^{1−α}` … follows from the ordered
integral"): with `‖A_{r'}‖ ≤ a_{|r'|}`, `‖B_r‖ ≤ β_r` and `‖B_r − I‖ ≤ β_r − 1`,
`β_r = ∏_{i<|r|}(1 + ε a_i)`. -/
theorem rdn_c14d_B_norm (M : SCClock.ClockData V) (hε : 0 ≤ M.ε)
    (Af : List (Finset V) → Matrix V V ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hA : ∀ r, ‖Af r‖ ≤ a r.length) :
    ∀ r : List (Finset V), ‖rdB M Af r‖ ≤ ∏ i ∈ range r.length, (1 + M.ε * a i) ∧
      ‖rdB M Af r - 1‖ ≤ ∏ i ∈ range r.length, (1 + M.ε * a i) - 1 := by
  intro r
  induction r with
  | nil => simp [rdB, rdn_c14d_norm_one_le]
  | cons N r ih =>
    obtain ⟨h1, h2⟩ := ih
    have hβ : 0 ≤ ∏ i ∈ range r.length, (1 + M.ε * a i) :=
      prod_nonneg fun i _ => by have := mul_nonneg hε (ha i); linarith
    have hBA : ‖M.ε • (rdB M Af r * Af r)‖ ≤
        M.ε * ((∏ i ∈ range r.length, (1 + M.ε * a i)) * a r.length) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hε
      exact mul_le_mul h1 (hA r) (norm_nonneg _) hβ
    have e1 : rdB M Af (N :: r) = rdB M Af r + M.ε • (rdB M Af r * Af r) := by
      simp only [rdB]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    have e2 : rdB M Af (N :: r) - 1 = (rdB M Af r - 1) + M.ε • (rdB M Af r * Af r) := by
      rw [e1]; abel
    rw [List.length_cons, prod_range_succ]
    refine ⟨?_, ?_⟩
    · rw [e1]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    · rw [e2]
      refine (norm_add_le _ _).trans ?_
      nlinarith

end opnorm

/-! ## §2. Small list and posterior facts -/

section facts

theorem rdn_c14d_list_sum_split {α : Type*} (g : α → ℝ) (p : α → Prop) [DecidablePred p] :
    ∀ L : List α, (L.map g).sum =
      ((L.filter p).map g).sum + ((L.filter (fun a => ¬ p a)).map g).sum
  | [] => by simp
  | a :: L => by
    have ih := rdn_c14d_list_sum_split g p L
    by_cases h : p a
    · simp [h, ih]; ring
    · simp [h, ih]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The only ordered path from a vertex to itself is the empty one. -/
theorem rdn_c14d_opaths_self (ord : Finset V → V → List V) (S : Finset V) (x : V) :
    SCGen.opaths ord S x x = [[]] := by
  simp [SCGen.opaths, SCGen.opathsN]

/-- A spin outside the vertex set has no covariance. -/
theorem rdn_c14d_covf_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ)
    {S : Finset V} {x : V} (hx : x ∉ S) (z : V) : SCGen.covf G c S x z = 0 := by
  rw [SCGen.covf_eq_hcCov]
  have h0 : ∀ J ∈ indepSets G S, SCClock.occ x J = 0 := fun J hJ => by
    unfold SCClock.occ
    rw [if_neg]
    exact fun h => hx ((SCClock.mem_indepSets.mp hJ).1 h)
  unfold SCClock.hcCov SCClock.hcE
  rw [sum_eq_zero (fun J hJ => by simp only [h0 J hJ, zero_mul, mul_zero]),
    sum_eq_zero (fun J hJ => by simp only [h0 J hJ, mul_zero])]
  simp

/-- **The posterior covariance is the hard-core covariance on the available graph** (clocks.md §2
"remove the announcing vertices and their neighbors, assigning the corresponding fixed spins. On
the available graph the activities are multiplied by `e^{-t}`"; `postE_eq_hcE`): announced spins
are constant under the posterior, so they drop out of the covariance. -/
theorem rdn_c14d_postCov_eq {M : SCClock.ClockData V} (hM : M.Valid) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (x z : V) :
    M.postCov A k x z = SCGen.covf M.G (M.actK k) (M.avail A) x z := by
  rw [SCGen.covf_eq_hcCov]
  unfold SCClock.ClockData.postCov SCClock.ClockData.postMean
  rw [SCClock.ClockData.postE_eq_hcE hM hA, SCClock.ClockData.postE_eq_hcE hM hA,
    SCClock.ClockData.postE_eq_hcE hM hA]
  set c := M.actK k
  set S := M.avail A
  have hc : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  have key : ∀ J ∈ indepSets M.G S, ∀ y,
      SCClock.occ y (A ∪ J) = SCClock.occ y A + SCClock.occ y J := by
    intro J hJ y
    have hd := SCClock.ClockData.disjoint_of_mem_avail hJ
    unfold SCClock.occ
    by_cases hyA : y ∈ A
    · have : y ∉ J := fun h => (disjoint_left.mp hd) h hyA
      simp [hyA, this]
    · by_cases hyJ : y ∈ J <;> simp [hyA, hyJ]
  set ox := SCClock.occ x A
  set oz := SCClock.occ z A
  set I := indepSets M.G S
  set w : Finset V → ℝ := fun J => ∏ v ∈ J, c v
  have hZ : SCClock.Zw M.G c S = ∑ J ∈ I, w J := rfl
  have hZ0 : 0 < SCClock.Zw M.G c S := SCClock.Zw_pos hc S
  set Z := SCClock.Zw M.G c S
  set sa := ∑ J ∈ I, w J * SCClock.occ x J
  set sb := ∑ J ∈ I, w J * SCClock.occ z J
  set sab := ∑ J ∈ I, w J * (SCClock.occ x J * SCClock.occ z J)
  have e1 : ∑ J ∈ I, w J * (SCClock.occ x (A ∪ J) * SCClock.occ z (A ∪ J)) =
      ox * oz * Z + ox * sb + oz * sa + sab := by
    rw [hZ]
    calc ∑ J ∈ I, w J * (SCClock.occ x (A ∪ J) * SCClock.occ z (A ∪ J))
        = ∑ J ∈ I, (ox * oz * w J + ox * (w J * SCClock.occ z J) +
            oz * (w J * SCClock.occ x J) + w J * (SCClock.occ x J * SCClock.occ z J)) :=
          sum_congr rfl fun J hJ => by rw [key J hJ x, key J hJ z]; ring
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have e2 : ∀ y, ∑ J ∈ I, w J * SCClock.occ y (A ∪ J) =
      SCClock.occ y A * Z + ∑ J ∈ I, w J * SCClock.occ y J := by
    intro y
    rw [hZ, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun J hJ => by rw [key J hJ y]; ring
  unfold SCClock.hcCov SCClock.hcE
  change (∑ J ∈ I, w J * (SCClock.occ x (A ∪ J) * SCClock.occ z (A ∪ J))) / Z -
      (∑ J ∈ I, w J * SCClock.occ x (A ∪ J)) / Z * ((∑ J ∈ I, w J * SCClock.occ z (A ∪ J)) / Z) =
    sab / Z - sa / Z * (sb / Z)
  rw [e1, e2 x, e2 z]
  have hZne : Z ≠ 0 := hZ0.ne'
  field_simp
  ring

end facts

/-! ## §3. The model: entries of `R_r`, `R^l_r`, `R^l_r − R^o_r`, `A_r` against the fixed-length kernels -/

section model

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The grid times of the model are exactly `t_k = k δ/(j+1)`. -/
theorem rdn_c14d_gridT_eq (j k : ℕ) :
    SCClock.gridT (epsJ δ (j + 1)) k = (k : ℝ) * (δ / ((j : ℝ) + 1)) := by
  unfold SCClock.gridT epsJ
  rw [sub_sub_cancel, Real.log_exp]
  push_cast
  ring

theorem rdn_c14d_iwT_nonneg {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (j : ℕ)
    (r : List (Finset V)) (l : ℕ) (x z : V) :
    0 ≤ rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l x z := by
  unfold rdIntRowT
  split_ifs
  · exact rd_intRow_nonneg (fun v => (hb v).1) _ rfl x l z
  · exact le_rfl

/-- `R_r(x,z)` by the ordered-path formula at the posterior (`SCGen.op_cov` on the available
graph at the posterior activities). -/
theorem rdn_c14d_R_paths {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) (hA : SCClock.annSet r ∈ indepSets G T) {x z : V}
    (hx : x ∈ (rdM G T b δ j).avail (SCClock.annSet r)) (hz : z ∈ T) :
    rdR (rdM G T b δ j) r x z =
      SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
        ((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).map
          (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
        ((rdM G T b δ j).a x *
          Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)) := by
  have hM := rdM_valid (G := G) (T := T) (fun v => (hb v).1) hδ j
  unfold rdR
  rw [if_pos (show z ∈ (rdM G T b δ j).B from hz),
    rdn_c14d_postCov_eq hM (A := SCClock.annSet r) hA]
  congr 1
  have hc := SCClock.ClockData.actK_nonneg hM r.length
  exact SCGen.op_cov _ (rdOrd_isSlotOrder G) hx z
    (fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hc R)).ne')

theorem rdn_c14d_postE_zero {M : SCClock.ClockData V} {A : Finset V}
    (hA : A ∉ indepSets M.G M.S) (k : ℕ) (f : Finset V → ℝ) : M.postE A k f = 0 := by
  unfold SCClock.ClockData.postE
  exact sum_eq_zero fun I _ => by rw [rd_postLaw_eq_zero hA k I, zero_mul]

/-- `R_r(x,·) = 0` off the available sources (and for impossible records). -/
theorem rdn_c14d_R_zero {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) {x z : V}
    (h : ¬ (SCClock.annSet r ∈ indepSets G T ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r))) :
    rdR (rdM G T b δ j) r x z = 0 := by
  have hM := rdM_valid (G := G) (T := T) (fun v => (hb v).1) hδ j
  unfold rdR
  split_ifs
  · by_cases hA : SCClock.annSet r ∈ indepSets G T
    · have hx : x ∉ (rdM G T b δ j).avail (SCClock.annSet r) := fun hx => h ⟨hA, hx⟩
      rw [rdn_c14d_postCov_eq hM (A := SCClock.annSet r) hA, rdn_c14d_covf_notMem _ _ hx, zero_div]
    · have hc : (rdM G T b δ j).postCov (SCClock.annSet r) r.length x z = 0 := by
        unfold SCClock.ClockData.postCov SCClock.ClockData.postMean
        rw [rdn_c14d_postE_zero (M := rdM G T b δ j) hA, rdn_c14d_postE_zero (M := rdM G T b δ j) hA]
        ring
      rw [hc, zero_div]
  · rfl

/-- `R^s_r(x,·) = 0` off the available sources (and for impossible records: `p = 0`). -/
theorem rdn_c14d_Rs_zero (α : ℝ) (j : ℕ) (r : List (Finset V)) {x z : V}
    (h : ¬ (SCClock.annSet r ∈ indepSets G T ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r))) :
    rdRs (rdM G T b δ j) (rdOrd G) α δ j r x z = 0 := by
  unfold rdRs
  split_ifs with hc
  · have hA : SCClock.annSet r ∉ indepSets G T := fun hA => h ⟨hA, hc.2.1⟩
    have hp : (rdM G T b δ j).postMean (SCClock.annSet r) r.length z = 0 :=
      rdn_c14d_postE_zero (M := rdM G T b δ j) hA _ _
    rw [hp, Real.sqrt_zero, mul_zero, div_zero]
  · rfl

/-- `R^l_r(x,z)` is the long-path part of the ordered-path formula. -/
theorem rdn_c14d_Rl_eq {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ)
    (r : List (Finset V)) (hr : r.length < j + 1) (hA : SCClock.annSet r ∈ indepSets G T)
    {x z : V} (hx : x ∈ (rdM G T b δ j).avail (SCClock.annSet r)) (hz : z ∈ T) :
    rdRl G T b α δ j r x z =
      SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
        (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
          (fun Γ => ¬ Γ.length ≤ cutL α δ (j + 1) r.length)).map
            (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
        ((rdM G T b δ j).a x *
          Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)) := by
  have hs : rdRs (rdM G T b δ j) (rdOrd G) α δ j r x z =
      SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
        (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
          (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)).map
            (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
        ((rdM G T b δ j).a x *
          Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)) := by
    unfold rdRs
    rw [if_pos ⟨hr, hx, hz⟩]
    rfl
  unfold rdRl
  rw [Matrix.sub_apply, rdn_c14d_R_paths (d := d) hb hδ j r hA hx hz, hs,
    rdn_c14d_list_sum_split _ (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)]
  ring

/-- **(C10) for `R^l`**: `|R^l_r(x,z)| ≤ C_R Σ_{cutL < l ≤ |V|} IW_l(x,z)`. -/
theorem rdn_c14d_Rl_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : r.length < j + 1) (x z : V) :
    |rdRl G T b α δ j r x z| ≤ rdCR d * ∑ l ∈ Ico (cutL α δ (j + 1) r.length + 1)
      (Fintype.card V + 1), rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l x z := by
  have hRHS : 0 ≤ rdCR d * ∑ l ∈ Ico (cutL α δ (j + 1) r.length + 1)
      (Fintype.card V + 1), rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l x z :=
    mul_nonneg (rdCR_nonneg d) (sum_nonneg fun l _ => rdn_c14d_iwT_nonneg hb j r l x z)
  set S := (rdM G T b δ j).avail (SCClock.annSet r)
  by_cases hc : SCClock.annSet r ∈ indepSets G T ∧ x ∈ S ∧ z ∈ T
  · rw [rdn_c14d_Rl_eq hb hδ α j r hr hc.1 hc.2.1 hc.2.2]
    refine (rd_R_paths_le hd hdeg hb hδ (rdOrd_isSlotOrder G) j r x z
      (fun Γ => ¬ Γ.length ≤ cutL α δ (j + 1) r.length) (by simp)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (rdCR_nonneg d)
    have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length) v := fun v =>
      mul_nonneg (hb v).1 (Real.exp_pos _).le
    refine (rd_filter_sum_le_family _ (fun Γ => rd_intW_nonneg d hbd Γ) _
      (Ico (cutL α δ (j + 1) r.length + 1) (Fintype.card V + 1)) (fun l Γ => Γ.length = l) _
      (fun Γ hΓ hP => ⟨Γ.length, ?_, rfl⟩)).trans (le_of_eq ?_)
    · have hlen : Γ.length < S.card + 1 := rd_opathsN_len (rdOrd G) z (S.card + 1) S x Γ hΓ
      have hS : S.card ≤ Fintype.card V := card_le_univ S
      rw [mem_Ico]
      exact ⟨by omega, by omega⟩
    · refine sum_congr rfl fun l _ => ?_
      unfold rdIntRowT
      rw [if_pos (show x ∈ (rdKappa G T b δ j (rdOrd G) r).T from hc.2.1)]
      rfl
  · have h0 : rdRl G T b α δ j r x z = 0 := by
      unfold rdRl
      rw [Matrix.sub_apply]
      by_cases hz : z ∈ T
      · have h' : ¬ (SCClock.annSet r ∈ indepSets G T ∧ x ∈ S) := fun h => hc ⟨h.1, h.2, hz⟩
        rw [rdn_c14d_R_zero (d := d) hb hδ j r h', rdn_c14d_Rs_zero α j r h', sub_zero]
      · have e1 : rdR (rdM G T b δ j) r x z = 0 := by
          unfold rdR; rw [if_neg (show z ∉ (rdM G T b δ j).B from hz)]
        have e2 : rdRs (rdM G T b δ j) (rdOrd G) α δ j r x z = 0 := by
          unfold rdRs; rw [if_neg (fun h => hz h.2.2)]
        rw [e1, e2, sub_zero]
    rw [h0, abs_zero]
    exact hRHS

/-- **(C10) for `R^l − R^o`** (`R^s_r(x,x) = R_r(x,x)`: only the empty path joins `x` to itself, so
the difference is minus the off-diagonal short part): `|(R^l_r − R^o_r)(x,z)| ≤
C_R Σ_{l ≤ cutL} IW_l(x,z)`. -/
theorem rdn_c14d_D_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : r.length < j + 1) (x z : V) :
    |(rdRl G T b α δ j r - rdRo G T b δ j r) x z| ≤ rdCR d * ∑ l ∈ range
      (cutL α δ (j + 1) r.length + 1), rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l x z := by
  have hRHS : 0 ≤ rdCR d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l x z :=
    mul_nonneg (rdCR_nonneg d) (sum_nonneg fun l _ => rdn_c14d_iwT_nonneg hb j r l x z)
  set S := (rdM G T b δ j).avail (SCClock.annSet r)
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  rw [Matrix.sub_apply]
  by_cases hxz : x = z
  · subst hxz
    have hRo : rdRo G T b δ j r x x = 0 := by unfold rdRo; rw [if_pos rfl]
    have hRl : rdRl G T b α δ j r x x = 0 := by
      by_cases hc : SCClock.annSet r ∈ indepSets G T ∧ x ∈ S ∧ x ∈ T
      · rw [rdn_c14d_Rl_eq hb hδ α j r hr hc.1 hc.2.1 hc.2.2, rdn_c14d_opaths_self]
        simp
      · unfold rdRl
        rw [Matrix.sub_apply]
        by_cases hz : x ∈ T
        · have h' : ¬ (SCClock.annSet r ∈ indepSets G T ∧ x ∈ S) := fun h => hc ⟨h.1, h.2, hz⟩
          rw [rdn_c14d_R_zero (d := d) hb hδ j r h', rdn_c14d_Rs_zero α j r h', sub_zero]
        · have e1 : rdR (rdM G T b δ j) r x x = 0 := by
            unfold rdR; rw [if_neg (show x ∉ (rdM G T b δ j).B from hz)]
          have e2 : rdRs (rdM G T b δ j) (rdOrd G) α δ j r x x = 0 := by
            unfold rdRs; rw [if_neg (fun h => hz h.2.2)]
          rw [e1, e2, sub_zero]
    rw [hRo, hRl, sub_zero, abs_zero]
    exact hRHS
  · have hRo : rdRo G T b δ j r x z = rdR (rdM G T b δ j) r x z := by
      unfold rdRo; rw [if_neg hxz]
    have hdiff : rdRl G T b α δ j r x z - rdRo G T b δ j r x z =
        -rdRs (rdM G T b δ j) (rdOrd G) α δ j r x z := by
      rw [hRo]; unfold rdRl; rw [Matrix.sub_apply]; ring
    rw [hdiff, abs_neg]
    unfold rdRs
    split_ifs with hc
    · set L := SCGen.opaths (rdOrd G) S x z
      have hfil : L.filter (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length) =
          L.filter (fun Γ => Γ ≠ [] ∧ Γ.length ≤ cutL α δ (j + 1) r.length) := by
        refine List.filter_congr fun Γ hΓ => ?_
        have hne : Γ ≠ [] := fun h0 =>
          hxz ((rd_path_props G (rdOrd_isSlotOrder G) z _ S x Γ hΓ).2.1 h0)
        simp [hne]
      rw [hfil]
      refine (rd_R_paths_le hd hdeg hb hδ (rdOrd_isSlotOrder G) j r x z
        (fun Γ => Γ ≠ [] ∧ Γ.length ≤ cutL α δ (j + 1) r.length) (by simp)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (rdCR_nonneg d)
      refine (rd_filter_sum_le_family _ (fun Γ => rd_intW_nonneg d hbd Γ) _
        (range (cutL α δ (j + 1) r.length + 1)) (fun l Γ => Γ.length = l) _
        (fun Γ _ hP => ⟨Γ.length, mem_range.mpr (by omega), rfl⟩)).trans (le_of_eq ?_)
      refine sum_congr rfl fun l _ => ?_
      unfold rdIntRowT
      rw [if_pos (show x ∈ (rdKappa G T b δ j (rdOrd G) r).T from hc.2.1)]
      rfl
    · rw [abs_zero]; exact hRHS

/-- **(C10) for `A`**, against the restricted kernels: `|A_r(x,z)| ≤ C_A Σ_{l ≤ cutL} IW_l(x,z)`
(`rd_abs_A_le_At`, every record). -/
theorem rdn_c14d_A_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (x z : V) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r x z| ≤
      (rdCA d • ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l) x z := by
  rw [rdn_c14d_smul_sum_apply]
  refine (rd_abs_A_le_At hd hdeg hb hδ α j r x z).trans ?_
  unfold rdAt
  split_ifs with h
  · refine le_of_eq (congrArg _ (sum_congr rfl fun l _ => ?_))
    unfold rdIntRowT
    rw [if_pos (show x ∈ (rdKappa G T b δ j (rdOrd G) r).T from h.2)]
  · exact mul_nonneg (by linarith [one_le_rdCA d])
      (sum_nonneg fun l _ => rdn_c14d_iwT_nonneg hb j r l x z)

end model

/-! ## §4. Operator norms along a record -/

/-- The constant of `‖B_r − I‖`: `U = 2 C_A √(2C_I)/(1−α)`. -/
def rdn_c14d_U (d : ℕ) (CI α : ℝ) : ℝ := 2 * rdCA d * Real.sqrt (2 * CI) / (1 - α)

/-- The constant of `‖R^l_r‖ ≤ C_L/t_k`: `C_L = C_R √(2C_I) (2 + c_I)/c_I`. -/
def rdn_c14d_CL (d : ℕ) (cI CI : ℝ) : ℝ := rdCR d * Real.sqrt (2 * CI) * ((2 + cI) / cI)

/-- The constant of `‖B_rR^l_r − R^o_r‖ ≤ C₃ t_{k+1}^{-α}`. -/
def rdn_c14d_C3 (d : ℕ) (cI CI α : ℝ) : ℝ :=
  2 * (rdn_c14d_U d CI α * Real.exp (rdn_c14d_U d CI α) * rdn_c14d_CL d cI CI) +
    2 * (rdCR d * Real.sqrt (2 * CI))

/-- **The constant of the node**: `C = C₃²/(1 − 2α)`. -/
def rdn_c14d_C (d : ℕ) (cI CI α : ℝ) : ℝ := rdn_c14d_C3 d cI CI α ^ 2 / (1 - 2 * α)

theorem rdn_c14d_U_nonneg (d : ℕ) {CI α : ℝ} (hα1 : α < 1) : 0 ≤ rdn_c14d_U d CI α :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [one_le_rdCA d]))
    (Real.sqrt_nonneg _)) (by linarith)

theorem rdn_c14d_CL_nonneg (d : ℕ) {cI CI : ℝ} (hcI : 0 < cI) : 0 ≤ rdn_c14d_CL d cI CI :=
  mul_nonneg (mul_nonneg (rdCR_nonneg d) (Real.sqrt_nonneg _)) (div_nonneg (by linarith) hcI.le)

section norms

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- **Single lengths** (clocks.md §4 "For each fixed length the rows with weights `W` have the
squared action bound … with the additional decay `C e^{-ctm}`"): `‖IW_l‖ ≤ √(2C_I) e^{-c_I m l/2}`,
`m = min(τ,1)`, from the row action of `intW_sq_le` and `Σ_x G_l(x,z) ≤ (d+1)/d ≤ 2`. -/
theorem rdn_c14d_iw_norm {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (κ : DescCfg V) (hκ : ∀ x ∈ κ.T, κ.Valid G d x) (l : ℕ) :
    ‖rdIntRowT G d κ l‖ ≤ Real.sqrt (2 * CI) * Real.exp (-(cI * min κ.τ 1 * l) / 2) := by
  set E := CI * Real.exp (-(cI * min κ.τ 1 * l)) with hEdef
  have hE : 0 ≤ E := mul_nonneg hCI (Real.exp_pos _).le
  have hN : Real.sqrt (2 * CI) * Real.exp (-(cI * min κ.τ 1 * l) / 2) = Real.sqrt (2 * E) := by
    rw [show 2 * E = (2 * CI) * Real.exp (-(cI * min κ.τ 1 * l)) by rw [hEdef]; ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * CI by positivity) (Real.exp _), rd_sqrt_exp]
  rw [hN]
  refine rdn_c14d_norm_le_of_act _ (Real.sqrt_nonneg _) fun g => ?_
  rw [Real.sq_sqrt (by positivity)]
  have hG0 : ∀ x z, 0 ≤ Walks.greenLen G d l x z := fun x z => by
    unfold Walks.greenLen
    exact sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  have hrow : ∀ x, (∑ z, rdIntRowT G d κ l x z * g z) ^ 2 ≤
      E * ∑ z, Walks.greenLen G d l x z * g z ^ 2 := by
    intro x
    by_cases hx : x ∈ κ.T
    · have e : ∀ z, rdIntRowT G d κ l x z = intRow G d κ x l z := fun z => by
        unfold rdIntRowT; rw [if_pos hx]
      simp only [e]
      exact hI κ x (hκ x hx) l g
    · have e : ∀ z, rdIntRowT G d κ l x z = 0 := fun z => by
        unfold rdIntRowT; rw [if_neg hx]
      simp only [e, zero_mul, sum_const_zero]
      rw [sq, zero_mul]
      exact mul_nonneg hE (sum_nonneg fun z _ => mul_nonneg (hG0 x z) (sq_nonneg _))
  have hcol : ∀ z, ∑ x, Walks.greenLen G d l x z ≤ 2 := by
    intro z
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc ∑ x, Walks.greenLen G d l x z = ∑ x, Walks.greenLen G d l z x :=
          sum_congr rfl fun x _ => SCTransport.v0b_greenLen_symm G d l x z
      _ ≤ ((d : ℝ) + 1) / d := SCTransport.v0b_rowSum G hd hdeg l z
      _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc ∑ x, (∑ z, rdIntRowT G d κ l x z * g z) ^ 2
      ≤ ∑ x, E * ∑ z, Walks.greenLen G d l x z * g z ^ 2 := sum_le_sum fun x _ => hrow x
    _ = E * ∑ z, g z ^ 2 * ∑ x, Walks.greenLen G d l x z := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ E * ∑ z, g z ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hcol z) (sq_nonneg _)) hE
    _ = 2 * E * ∑ z, g z ^ 2 := by rw [← sum_mul]; ring

/-- The configuration of a record is valid at every available source. -/
theorem rdn_c14d_kappa_valid {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) :
    ∀ x ∈ (rdKappa G T b δ j (rdOrd G) r).T, (rdKappa G T b δ j (rdOrd G) r).Valid G d x :=
  fun x hx => ⟨hx, hb, rd_gridT_nonneg hδ j r.length, rdOrd_isSlotOrder G⟩

/-- The crude single-length bound `‖IW_l‖ ≤ √(2C_I)` along a record. -/
theorem rdn_c14d_iw_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ) (r : List (Finset V)) (l : ℕ) :
    ‖rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l‖ ≤ Real.sqrt (2 * CI) := by
  refine (rdn_c14d_iw_norm hd hdeg hCI hI _ (rdn_c14d_kappa_valid hb hδ j r) l).trans ?_
  have hm : 0 ≤ min (rdKappa G T b δ j (rdOrd G) r).τ 1 :=
    le_min (rd_gridT_nonneg hδ j r.length) zero_le_one
  have he : Real.exp (-(cI * min (rdKappa G T b δ j (rdOrd G) r).τ 1 * l) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ cI * min (rdKappa G T b δ j (rdOrd G) r).τ 1 * l := by positivity
    linarith
  calc Real.sqrt (2 * CI) * Real.exp (-(cI * min (rdKappa G T b δ j (rdOrd G) r).τ 1 * l) / 2)
      ≤ Real.sqrt (2 * CI) * 1 := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * CI) := mul_one _

/-- The length cutoff: `cutL + 1 ≤ 2 t_{k+1}^{-α}` (`t_{k+1} = (k+1)δ/(j+1) ≤ 1`). -/
theorem rdn_c14d_cut_le (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {j k : ℕ} (hk : k ≤ j) :
    ((cutL α δ (j + 1) k : ℕ) : ℝ) + 1 ≤ 2 * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-α) := by
  set u := ((k : ℝ) + 1) * (δ / ((j : ℝ) + 1)) with hu
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    have hkj : ((k : ℝ) + 1) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hj]; exact_mod_cast (by omega : k + 1 ≤ j + 1)
    have hk0 : 0 ≤ ((k : ℝ) + 1) / ((j : ℝ) + 1) := by positivity
    rw [hu, show ((k : ℝ) + 1) * (δ / ((j : ℝ) + 1)) = ((k : ℝ) + 1) / ((j : ℝ) + 1) * δ by ring]
    nlinarith
  have hcut : cutL α δ (j + 1) k = ⌊u ^ (-α)⌋₊ := by
    unfold cutL
    rw [hu]
    congr 3
    push_cast
    ring
  have hupow : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have := Nat.floor_le (le_trans zero_le_one hupow)
  rw [hcut]
  linarith

/-- `‖A_r‖ ≤ C_A √(2C_I) (cutL + 1)` for every record. -/
theorem rdn_c14d_A_norm {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V)) :
    ‖rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r‖ ≤
      rdCA d * Real.sqrt (2 * CI) * ((cutL α δ (j + 1) r.length : ℝ) + 1) := by
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  refine (rdn_c14d_norm_le_of_dom _ _ (rdn_c14d_A_le (by omega) hdeg hb hδ α j r)).trans
    ((rdn_c14d_norm_smul_sum _ hCA _ _).trans ?_)
  calc rdCA d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
        ‖rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l‖
      ≤ rdCA d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1), Real.sqrt (2 * CI) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
          rdn_c14d_iw_le hd hdeg hcI hCI hI hb hδ j r l) hCA
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `‖R^l_r − R^o_r‖ ≤ C_R √(2C_I) (cutL + 1)` before the horizon. -/
theorem rdn_c14d_D_norm {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : r.length < j + 1) :
    ‖rdRl G T b α δ j r - rdRo G T b δ j r‖ ≤
      rdCR d * Real.sqrt (2 * CI) * ((cutL α δ (j + 1) r.length : ℝ) + 1) := by
  refine (rdn_c14d_norm_le_of_dom _ (rdCR d • ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l) fun x z =>
      (rdn_c14d_D_le (by omega) hdeg hb hδ α j r hr x z).trans_eq
        (rdn_c14d_smul_sum_apply _ _ _ x z).symm).trans
    ((rdn_c14d_norm_smul_sum _ (rdCR_nonneg d) _ _).trans ?_)
  calc rdCR d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
        ‖rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l‖
      ≤ rdCR d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1), Real.sqrt (2 * CI) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
          rdn_c14d_iw_le hd hdeg hcI hCI hI hb hδ j r l) (rdCR_nonneg d)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **`‖R^l_r‖ ≤ C_L/t_k`** for `1 ≤ k ≤ j` (clocks.md §5 "`‖R_t^l‖ ≤ C/t` … sum the
single-length bounds"): the decay `e^{-c_I t_k l/2}` of the lengths `l > cutL`, geometric sum. -/
theorem rdn_c14d_Rl_norm {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (α : ℝ) (j : ℕ)
    (r : List (Finset V)) (hr1 : 1 ≤ r.length) (hr : r.length ≤ j) :
    ‖rdRl G T b α δ j r‖ ≤
      rdn_c14d_CL d cI CI / ((r.length : ℝ) * (δ / ((j : ℝ) + 1))) := by
  set t := (r.length : ℝ) * (δ / ((j : ℝ) + 1)) with ht
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ r.length := by exact_mod_cast hr1
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have hkj : (r.length : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hj]; exact_mod_cast (by omega : r.length ≤ j + 1)
    have hk0 : 0 ≤ (r.length : ℝ) / ((j : ℝ) + 1) := by positivity
    rw [ht, show (r.length : ℝ) * (δ / ((j : ℝ) + 1)) = (r.length : ℝ) / ((j : ℝ) + 1) * δ by ring]
    nlinarith
  set κ := rdKappa G T b δ j (rdOrd G) r
  have hτ : κ.τ = t := rdn_c14d_gridT_eq j r.length
  have hmin : min κ.τ 1 = t := by rw [hτ]; exact min_eq_left ht1
  set y := cI * t / 2 with hy
  have hy0 : 0 < y := by positivity
  set q := Real.exp (-y) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq]
    calc Real.exp (-y) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hqy : q * (1 + y) ≤ 1 := by
    have h1 := Real.add_one_le_exp y
    have h2 : q * Real.exp y = 1 := by rw [hq, ← Real.exp_add]; simp
    nlinarith
  set m := cutL α δ (j + 1) r.length + 1
  set n := Fintype.card V + 1
  set sI := Real.sqrt (2 * CI)
  have hsI : 0 ≤ sI := Real.sqrt_nonneg _
  -- the norm against the kernels
  have h1 : ‖rdRl G T b α δ j r‖ ≤ rdCR d * ∑ l ∈ Ico m n, ‖rdIntRowT G d κ l‖ :=
    (rdn_c14d_norm_le_of_dom _ (rdCR d • ∑ l ∈ Ico m n, rdIntRowT G d κ l) fun x z =>
      (rdn_c14d_Rl_le (by omega) hdeg hb hδ0.le α j r (by omega) x z).trans_eq
        (rdn_c14d_smul_sum_apply _ _ _ x z).symm).trans
      (rdn_c14d_norm_smul_sum _ (rdCR_nonneg d) _ _)
  have h2 : ∀ l, ‖rdIntRowT G d κ l‖ ≤ sI * q ^ l := by
    intro l
    refine (rdn_c14d_iw_norm hd hdeg hCI hI κ (rdn_c14d_kappa_valid hb hδ0.le j r) l).trans
      (le_of_eq ?_)
    rw [hmin, hq, ← Real.exp_nat_mul]
    congr 2
    rw [hy]; ring
  have hgeom : ∑ l ∈ Ico m n, q ^ l ≤ q ^ m / (1 - q) := geom_sum_Ico_le_of_lt_one hq0 hq1
  have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hkey : q ^ m / (1 - q) ≤ (2 + cI) / (cI * t) := by
    have h1q : 0 < 1 - q := by linarith
    rw [div_le_div_iff₀ h1q (by positivity)]
    have e1 : y ≤ (1 - q) * (1 + y) := by nlinarith
    have e2 : 2 * y * (1 + y) ≤ (2 + cI) * y := by
      have : 2 * y ≤ cI := by rw [hy]; nlinarith
      nlinarith
    have e3 : (2 * y) * (1 + y) ≤ ((2 + cI) * (1 - q)) * (1 + y) := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 + cI)
      nlinarith
    have e4 : 2 * y ≤ (2 + cI) * (1 - q) := le_of_mul_le_mul_right e3 (by positivity)
    have e5 : cI * t = 2 * y := by rw [hy]; ring
    rw [e5]
    nlinarith
  calc ‖rdRl G T b α δ j r‖ ≤ rdCR d * ∑ l ∈ Ico m n, ‖rdIntRowT G d κ l‖ := h1
    _ ≤ rdCR d * ∑ l ∈ Ico m n, sI * q ^ l :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => h2 l) (rdCR_nonneg d)
    _ = rdCR d * sI * ∑ l ∈ Ico m n, q ^ l := by rw [← mul_sum]; ring
    _ ≤ rdCR d * sI * ((2 + cI) / (cI * t)) :=
        mul_le_mul_of_nonneg_left (hgeom.trans hkey) (mul_nonneg (rdCR_nonneg d) hsI)
    _ = rdCR d * sI * ((2 + cI) / cI) / t := by ring
    _ = rdn_c14d_CL d cI CI / t := rfl

/-- **`‖B_r − I‖ ≤ U e^U t_k^{1−α}`** (clocks.md §5 "`‖B_t − I‖ ≤ Ct^{1−α}` … follows from the
ordered integral"): `‖B_r − I‖ ≤ ∏(1 + ε‖A_i‖) − 1 ≤ e^u − 1 ≤ u e^u`, `u = Σ_{i<k} ε‖A_i‖ ≤
U t_k^{1−α}` (`SCClock.riemann_rpow`). -/
theorem rdn_c14d_B_norm_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (j : ℕ) (r : List (Finset V)) (hr : r.length ≤ j) :
    ‖rdBm G T b α δ j r - 1‖ ≤ rdn_c14d_U d CI α * Real.exp (rdn_c14d_U d CI α) *
      ((r.length : ℝ) * (δ / ((j : ℝ) + 1))) ^ (1 - α) := by
  set M := rdM G T b δ j
  set h := δ / ((j : ℝ) + 1) with hh
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hε0 : 0 ≤ M.ε := (rd_eps_facts hδ0.le j).2.1
  have hεh : M.ε ≤ h := (rd_eps_facts hδ0.le j).2.2.1
  set sI := Real.sqrt (2 * CI)
  have hsI : 0 ≤ sI := Real.sqrt_nonneg _
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  set a : ℕ → ℝ := fun i => rdCA d * sI * ((cutL α δ (j + 1) i : ℝ) + 1) with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i => by simp only [ha_def]; positivity
  have hB := (rdn_c14d_B_norm M hε0 (rdAf M (rdRs M (rdOrd G) α δ j)) a ha
    (fun r' => rdn_c14d_A_norm hd hdeg hcI hCI hI hb hδ0.le α j r') r).2
  set k := r.length
  have hU0 : 0 ≤ rdn_c14d_U d CI α := rdn_c14d_U_nonneg d hα1
  set U := rdn_c14d_U d CI α
  -- the exponent
  have hsum : ∑ i ∈ range k, M.ε * a i ≤ U * ((k : ℝ) * h) ^ (1 - α) := by
    have hi : ∀ i ∈ range k, M.ε * a i ≤ 2 * rdCA d * sI * (h * (((i : ℝ) + 1) * h) ^ (-α)) := by
      intro i hi
      have hik : i ≤ j := by have := mem_range.mp hi; omega
      have hc := rdn_c14d_cut_le hδ0 hδ1 hα0 hik
      have hai : a i ≤ rdCA d * sI * (2 * (((i : ℝ) + 1) * h) ^ (-α)) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg hCA hsI)
      have hpow0 : 0 ≤ (((i : ℝ) + 1) * h) ^ (-α) := Real.rpow_nonneg (by positivity) _
      calc M.ε * a i ≤ h * (rdCA d * sI * (2 * (((i : ℝ) + 1) * h) ^ (-α))) :=
            mul_le_mul hεh hai (ha i) hh0.le
        _ = _ := by ring
    have hr := SCClock.riemann_rpow hα0 hα1 hh0 k
    calc ∑ i ∈ range k, M.ε * a i
        ≤ ∑ i ∈ range k, 2 * rdCA d * sI * (h * (((i : ℝ) + 1) * h) ^ (-α)) := sum_le_sum hi
      _ = 2 * rdCA d * sI * ∑ i ∈ range k, h * (((i : ℝ) + 1) * h) ^ (-α) := by rw [mul_sum]
      _ ≤ 2 * rdCA d * sI * (((k : ℝ) * h) ^ (1 - α) / (1 - α)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = U * ((k : ℝ) * h) ^ (1 - α) := by unfold U rdn_c14d_U; ring
  have hkh1 : (k : ℝ) * h ≤ 1 := by
    have hkj : (k : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hj]; exact_mod_cast (by omega : k ≤ j + 1)
    have hk0 : 0 ≤ (k : ℝ) / ((j : ℝ) + 1) := by positivity
    rw [hh, show (k : ℝ) * (δ / ((j : ℝ) + 1)) = (k : ℝ) / ((j : ℝ) + 1) * δ by ring]
    nlinarith
  set w := ((k : ℝ) * h) ^ (1 - α)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have hw1 : w ≤ 1 := Real.rpow_le_one (by positivity) hkh1 (by linarith)
  set u := U * w
  have hu0 : 0 ≤ u := mul_nonneg hU0 hw0
  have huU : u ≤ U := by
    calc u = U * w := rfl
      _ ≤ U * 1 := mul_le_mul_of_nonneg_left hw1 hU0
      _ = U := mul_one U
  have hprod : ∏ i ∈ range k, (1 + M.ε * a i) ≤ Real.exp u := by
    calc ∏ i ∈ range k, (1 + M.ε * a i) ≤ ∏ i ∈ range k, Real.exp (M.ε * a i) := by
          refine prod_le_prod₀ (fun i _ => by have := mul_nonneg hε0 (ha i); linarith)
            fun i _ => ?_
          have := Real.add_one_le_exp (M.ε * a i); linarith
      _ = Real.exp (∑ i ∈ range k, M.ε * a i) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hsum
  have hexp : Real.exp u - 1 ≤ u * Real.exp U := by
    have h1 := Real.add_one_le_exp (-u)
    have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp u ≤ Real.exp U := Real.exp_le_exp.mpr huU
    have h4 : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith [Real.exp_pos u]
    nlinarith
  calc ‖rdBm G T b α δ j r - 1‖ ≤ ∏ i ∈ range k, (1 + M.ε * a i) - 1 := hB
    _ ≤ Real.exp u - 1 := by linarith
    _ ≤ u * Real.exp U := hexp
    _ = U * Real.exp U * w := by ring

/-- **The per-record operator bound** (clocks.md §5 "The difference `B_tR_t^l − R_t^o` therefore
has operator norm at most `Ct^{-α}`"): `‖B_rR^l_r − R^o_r‖ ≤ C₃ t_{k+1}^{-α}` for `k = |r| ≤ j`. -/
theorem rdn_c14d_rec_norm {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ}
    (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (j : ℕ) (r : List (Finset V)) (hr : r.length ≤ j) :
    ‖rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r‖ ≤
      rdn_c14d_C3 d cI CI α * (((r.length : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-α) := by
  set h := δ / ((j : ℝ) + 1) with hh
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  set k := r.length with hk
  set p := (((k : ℝ) + 1) * h) ^ (-α)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  have hU0 : 0 ≤ rdn_c14d_U d CI α := rdn_c14d_U_nonneg d hα1
  set U := rdn_c14d_U d CI α
  have hCL0 : 0 ≤ rdn_c14d_CL d cI CI := rdn_c14d_CL_nonneg d hcI
  set CL := rdn_c14d_CL d cI CI
  set sI := Real.sqrt (2 * CI)
  have hsI : 0 ≤ sI := Real.sqrt_nonneg _
  have hsplit : rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r =
      (rdBm G T b α δ j r - 1) * rdRl G T b α δ j r +
        (rdRl G T b α δ j r - rdRo G T b δ j r) := by
    rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have hD : ‖rdRl G T b α δ j r - rdRo G T b δ j r‖ ≤ 2 * (rdCR d * sI) * p := by
    refine (rdn_c14d_D_norm hd hdeg hcI hCI hI hb hδ0.le α j r (by omega)).trans ?_
    have hc := rdn_c14d_cut_le hδ0 hδ1 hα0 hr
    calc rdCR d * sI * ((cutL α δ (j + 1) k : ℝ) + 1) ≤ rdCR d * sI * (2 * p) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (rdCR_nonneg d) hsI)
      _ = 2 * (rdCR d * sI) * p := by ring
  have hBR : ‖rdBm G T b α δ j r - 1‖ * ‖rdRl G T b α δ j r‖ ≤ 2 * (U * Real.exp U * CL) * p := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by rw [← hk]; exact hk0)
      have h0 : rdBm G T b α δ j r - 1 = 0 := by rw [hr0]; simp [rdBm, rdB]
      rw [h0, norm_zero, zero_mul]
      positivity
    · have hB := rdn_c14d_B_norm_le (T := T) hd hdeg hcI hCI hI hb hδ0 hδ1 hα0 hα1 j r hr
      have hR := rdn_c14d_Rl_norm (T := T) hd hdeg hcI hCI hI hb hδ0 hδ1 α j r hk1 hr
      set t := (k : ℝ) * h
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have ht0 : 0 < t := by positivity
      have hpow : t ^ (1 - α) / t = t ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one]
        field_simp
      have hmono : t ^ (-α) ≤ 2 * p := by
        have hle : ((k : ℝ) + 1) * h / 2 ≤ t := by
          have : ((k : ℝ) + 1) / 2 ≤ k := by linarith
          calc ((k : ℝ) + 1) * h / 2 = ((k : ℝ) + 1) / 2 * h := by ring
            _ ≤ k * h := mul_le_mul_of_nonneg_right this hh0.le
        have h1 : t ^ (-α) ≤ (((k : ℝ) + 1) * h / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
        have h2 : (((k : ℝ) + 1) * h / 2) ^ (-α) = p / (2 : ℝ) ^ (-α) :=
          Real.div_rpow (by positivity) (by norm_num) _
        have h3 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
        have h5 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
        rw [h2] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ h5]
        rw [h4] at h3
        nlinarith
      calc ‖rdBm G T b α δ j r - 1‖ * ‖rdRl G T b α δ j r‖
          ≤ (U * Real.exp U * t ^ (1 - α)) * (CL / t) :=
            mul_le_mul hB hR (norm_nonneg _) (by positivity)
        _ = U * Real.exp U * CL * (t ^ (1 - α) / t) := by ring
        _ = U * Real.exp U * CL * t ^ (-α) := by rw [hpow]
        _ ≤ U * Real.exp U * CL * (2 * p) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 * (U * Real.exp U * CL) * p := by ring
  rw [hsplit]
  calc ‖(rdBm G T b α δ j r - 1) * rdRl G T b α δ j r + (rdRl G T b α δ j r - rdRo G T b δ j r)‖
      ≤ ‖rdBm G T b α δ j r - 1‖ * ‖rdRl G T b α δ j r‖ +
          ‖rdRl G T b α δ j r - rdRo G T b δ j r‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
    _ ≤ 2 * (U * Real.exp U * CL) * p + 2 * (rdCR d * sI) * p := add_le_add hBR hD
    _ = rdn_c14d_C3 d cI CI α * p := by unfold rdn_c14d_C3; ring

end norms

/-! ## §5. The time sum and the node -/

/-- **(C14) for `B_rR^l_r − R^o_r` at one instance and one grid** (clocks.md §5 "… operator norm at
most `Ct^{-α}`, which is square integrable"): with `‖X_r‖ ≤ C₃ t_{k+1}^{-α}`, `Σ_r P(r) = 1`,
`ε ≤ h` and `Σ_{k≤j} h t_{k+1}^{-2α} ≤ δ^{1−2α}/(1−2α) ≤ 1/(1−2α)`. -/
theorem rdn_c14d_inst {d : ℕ} (hd : 2 ≤ d) {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {T : Finset V} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {α δ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j : ℕ) (f : V → ℝ) :
    ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
      (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
        ∑ z, (∑ x, (rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r) x z * f x) ^ 2 ≤
      rdn_c14d_C d cI CI α * ∑ x, f x ^ 2 := by
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0.le j
  set h := δ / ((j : ℝ) + 1) with hh
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hε0 : 0 ≤ M.ε := (rd_eps_facts hδ0.le j).2.1
  have hεh : M.ε ≤ h := (rd_eps_facts hδ0.le j).2.2.1
  set C3 := rdn_c14d_C3 d cI CI α
  set F := ∑ x, f x ^ 2
  have hF : 0 ≤ F := sum_nonneg fun x _ => sq_nonneg _
  have h2α : 0 < 1 - 2 * α := by linarith
  set B : ℕ → ℝ := fun k => C3 ^ 2 * (((k : ℝ) + 1) * h) ^ (-(2 * α)) * F with hB
  have hB0 : ∀ k, 0 ≤ B k := fun k => by
    simp only [hB]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) hF
  have hrec : ∀ k ∈ range (j + 1), ∀ r ∈ M.recs k,
      ∑ z, (∑ x, (rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r) x z * f x) ^ 2 ≤
        B k := by
    intro k hk r hr
    have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hkj : k ≤ j := by have := mem_range.mp hk; omega
    have hN := rdn_c14d_rec_norm (T := T) (by omega) hdeg hcI hCI hI hb hδ0 hδ1 hα0.le
      (by linarith) j r (by rw [hlen]; exact hkj)
    rw [hlen] at hN
    set X := rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r
    set x0 := ((k : ℝ) + 1) * h
    have hx0 : 0 < x0 := by positivity
    have hsq : ‖X‖ ^ 2 ≤ (C3 * x0 ^ (-α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    have hp2 : (x0 ^ (-α)) ^ 2 = x0 ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    refine (rdn_c14d_col_le X f).trans ?_
    calc ‖X‖ ^ 2 * F ≤ (C3 * x0 ^ (-α)) ^ 2 * F := mul_le_mul_of_nonneg_right hsq hF
      _ = B k := by simp only [hB]; rw [mul_pow, hp2]
  have hstep : ∀ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, (∑ x, (rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r) x z * f x) ^ 2 ≤
      M.ε * B k := by
    intro k hk
    calc ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          ∑ z, (∑ x, (rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r) x z * f x) ^ 2
        ≤ ∑ r ∈ M.recs k, M.recordProb r * M.ε * B k :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrec k hk r hr)
            (mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hε0)
      _ = M.ε * B k := by
          rw [← sum_mul, ← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]
  have hriem := SCClock.riemann_rpow (α := 2 * α) (by linarith) (by linarith) hh0 (j + 1)
  have hjh : (((j + 1 : ℕ) : ℝ) * h) = δ := by
    rw [hh]; push_cast; field_simp
  rw [hjh] at hriem
  have hδpow : δ ^ (1 - 2 * α) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 h2α.le
  calc ∑ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, (∑ x, (rdBm G T b α δ j r * rdRl G T b α δ j r - rdRo G T b δ j r) x z * f x) ^ 2
      ≤ ∑ k ∈ range (j + 1), M.ε * B k := sum_le_sum hstep
    _ ≤ ∑ k ∈ range (j + 1), h * B k :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right hεh (hB0 k)
    _ = C3 ^ 2 * F * ∑ k ∈ range (j + 1), h * (((k : ℝ) + 1) * h) ^ (-(2 * α)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [hB]
        ring
    _ ≤ C3 ^ 2 * F * (δ ^ (1 - 2 * α) / (1 - 2 * α)) :=
        mul_le_mul_of_nonneg_left hriem (mul_nonneg (sq_nonneg _) hF)
    _ ≤ C3 ^ 2 * F * (1 / (1 - 2 * α)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hF)
        exact div_le_div_of_nonneg_right hδpow h2α.le
    _ = rdn_c14d_C d cI CI α * F := by unfold rdn_c14d_C; ring

/-- **[C14-D] from `intW_sq_le` alone** (the other two `may_assume` inputs are not needed):
`α₀ = 1/4`, `δ₀ = 1`, `C = C₃²/(1−2α)`, `j₀ = 0`. -/
theorem rdn_c14d_of_intW {d : ℕ} (hd : 2 ≤ d) (H_intW_sq_le : IntWSqStmt d) : RdC14dNode d := by
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := H_intW_sq_le
  refine ⟨1 / 4, by norm_num, fun α hα0 hα1 => ⟨1, one_pos, le_rfl, fun δ hδ0 hδ1 => ?_⟩⟩
  refine ⟨rdn_c14d_C d cI CI α, div_nonneg (sq_nonneg _) (by linarith), ?_⟩
  intro V _ _ P t u hu T b hT hbT
  refine ⟨0, fun j _ f _ => ?_⟩
  have hdeg : ∀ v, P.GS.degree v ≤ d + 1 := fun v => P.GS_degree_le v
  exact rdn_c14d_inst hd hcI hCI hdeg (hI V P.GS hdeg) hT.2 hα0 hα1 hδ0 hδ1 j f

/-- **[C14-D]** (clocks.md §5: "Now `‖R_t^o − R_t^l‖ ≤ Ct^{-α}`, `‖R_t^l‖ ≤ C/t`,
`‖B_t − I‖ ≤ Ct^{1−α}` … The difference `B_tR_t^l − R_t^o` therefore has operator norm at most
`Ct^{-α}`, which is square integrable. This proves (C14)"). Signature of
`frozen/scclkrows/plan2/PlanSigs2.lean`. -/
theorem rdn_c14d {d : ℕ} (hd : 2 ≤ d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d) : RdC14dNode d :=
  rdn_c14d_of_intW hd H_intW_sq_le

/-- The same theorem under the name requested by the prover task. -/
theorem rdn_c14d_proof {d : ℕ} (hd : 2 ≤ d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d) : RdC14dNode d :=
  rdn_c14d hd H_mrow_sq_le H_mrow_allLen H_intW_sq_le

end NP
end SCClkRows
end CritFPTAS
