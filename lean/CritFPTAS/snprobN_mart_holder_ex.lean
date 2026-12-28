import CritFPTAS.SCProbKernel

/-!
# snprob node `mart_holder_ex` (MART-CANON: the Hölder corollary of MART in the kernel model)

Frozen statement: `CritFPTAS.SCProb.mart_holder_ex` (`SCProbNodes.lean:69`, v1, sha256 of
`SCProbNodes.lean` `5fae0e83…2b3e`).  Design report `reports/SCPROB-design.md` §11.2, §12.

Source (`G8-readout-B25-B26-D6.md`, S2): "Hence for every V ≥ 0 and r > 1:
E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}."

`may_assume`: `mart_nn` (hypothesis `H_mart_nn`, the frozen statement of `SCProb.mart_nn`
specialised to this node's alphabet `α`).

Proof: `ex_eq_sum` (SCProbKernel) turns both sides into finite weighted sums over `Fin n → α` with
the weights `exW κ n []` (nonnegative because `κ ≥ 0`); `pathProd (Y e^{−A}) = pathProd Y ·
e^{−pathSum A}`; then Hölder with exponents `(r, r/(r−1))` on
`W · V · P^{1/r} = (W · P e^{−S})^{1/r} · W^{(r−1)/r} V e^{S/r}`, with `Σ W · P e^{−S} ≤ 1` from
`mart_nn` at the empty history.  The finite-sum Hölder step is the Hölder part of M2's
`CritFPTAS.AH.mart_holder` (`AHRDMart.lean`), adapted to abstract weights.

Reused: `CritFPTAS.SCProb.{exW, ex_eq_sum, pathProd, pathSum, pathProd_nil, pathProd_concat,
pathSum_concat, pathProd_nonneg}` (SCProbKernel); `Real.inner_le_Lp_mul_Lq_of_nonneg`,
`Real.holderConjugate_iff_eq_conjExponent`, `Real.mul_rpow`, `Real.rpow_add'`, `Real.rpow_mul`,
`Real.rpow_le_one`, `Real.exp_add`, `Real.exp_mul` (Mathlib).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

variable {α : Type*} [Fintype α]

/-- The weights of `ex` are nonnegative for any nonnegative kernel (copy of `SCProb.exW_nonneg`
with `IsKernel κ` weakened to `κ ≥ 0`). -/
private theorem mart_holder_ex_exW_nonneg (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a)
    (n : ℕ) (w : List α) (u : Fin n → α) : 0 ≤ exW κ n w u := by
  induction n generalizing w with
  | zero => simp [exW]
  | succ n ih => exact mul_nonneg (hκ _ _) (ih _ _)

/-- `pathProd (Y e^{−A}) = pathProd Y · e^{−Σ A}` along any history. -/
private theorem mart_holder_ex_pathProd_exp (Y : List α → α → ℝ) (A : List α → ℝ)
    (w : List α) :
    pathProd (fun v a => Y v a * Real.exp (-A v)) w =
      pathProd Y w * Real.exp (-pathSum (fun v _ => A v) w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [pathProd_concat, pathProd_concat, pathSum_concat, ih, neg_add, Real.exp_add]
    ring

/-- The Hölder step on a finite weighted sum (abstract weights `W ≥ 0`): if
`Σ W P e^{−S} ≤ 1` then `Σ W V P^{1/r} ≤ (Σ W V^{r'} e^{(r'/r) S})^{1/r'}`, `r' = r/(r−1)`. -/
private theorem mart_holder_ex_holder {ι : Type*} [Fintype ι] (W P S V : ι → ℝ)
    (hW : ∀ i, 0 ≤ W i) (hP : ∀ i, 0 ≤ P i) (hV : ∀ i, 0 ≤ V i)
    (hM : ∑ i, W i * (P i * Real.exp (-S i)) ≤ 1) {r : ℝ} (hr : 1 < r) :
    ∑ i, W i * (V i * P i ^ (1 / r)) ≤
      (∑ i, W i * (V i ^ (r / (r - 1)) * Real.exp (r / (r - 1) / r * S i))) ^ ((r - 1) / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = r / (r - 1) := ⟨_, rfl⟩
  have hrq : r.HolderConjugate q := by
    rw [hqdef, Real.holderConjugate_iff_eq_conjExponent hr]
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hinv : 1 / r + 1 / q = 1 := by rw [hqdef]; field_simp; ring
  have hZ0 : ∀ i, 0 ≤ P i * Real.exp (-S i) := fun i => mul_nonneg (hP i) (Real.exp_pos _).le
  set f : ι → ℝ := fun i => (W i * (P i * Real.exp (-S i))) ^ (1 / r) with hf
  set g : ι → ℝ := fun i => W i ^ (1 / q) * (V i * Real.exp (1 / r * S i)) with hg
  have hfg : ∀ i, W i * (V i * P i ^ (1 / r)) = f i * g i := by
    intro i
    simp only [hf, hg]
    rw [Real.mul_rpow (hW i) (hZ0 i), Real.mul_rpow (hP i) (Real.exp_pos _).le, ← Real.exp_mul]
    have hlaw : W i ^ (1 / r) * W i ^ (1 / q) = W i := by
      rw [← Real.rpow_add' (hW i) (by rw [hinv]; norm_num), hinv, Real.rpow_one]
    have hexp : Real.exp (-S i * (1 / r)) * Real.exp (1 / r * S i) = 1 := by
      rw [← Real.exp_add, show -S i * (1 / r) + 1 / r * S i = 0 by ring, Real.exp_zero]
    calc W i * (V i * P i ^ (1 / r))
        = (W i ^ (1 / r) * W i ^ (1 / q)) * (V i * P i ^ (1 / r)) *
            (Real.exp (-S i * (1 / r)) * Real.exp (1 / r * S i)) := by
          rw [hlaw, hexp, mul_one]
      _ = _ := by ring
  have hf0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i := fun i _ =>
    Real.rpow_nonneg (mul_nonneg (hW i) (hZ0 i)) _
  have hg0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ g i := fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hW i) _) (mul_nonneg (hV i) (Real.exp_pos _).le)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hrq hf0 hg0
  have hfr : ∑ i, f i ^ r = ∑ i, W i * (P i * Real.exp (-S i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    rw [← Real.rpow_mul (mul_nonneg (hW i) (hZ0 i)), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hgq : ∑ i, g i ^ q = ∑ i, W i * (V i ^ (r / (r - 1)) *
      Real.exp (r / (r - 1) / r * S i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]
    rw [Real.mul_rpow (Real.rpow_nonneg (hW i) _) (mul_nonneg (hV i) (Real.exp_pos _).le),
      ← Real.rpow_mul (hW i), one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (hV i) (Real.exp_pos _).le, ← Real.exp_mul, hqdef]
    congr 3
    ring
  rw [hfr, hgq] at hH
  have h1 : (∑ i, W i * (P i * Real.exp (-S i))) ^ (1 / r) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (hZ0 i)) hM
      (by positivity)
  have h2 : 0 ≤ (∑ i, W i * (V i ^ (r / (r - 1)) *
      Real.exp (r / (r - 1) / r * S i))) ^ (1 / q) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hW i)
      (mul_nonneg (Real.rpow_nonneg (hV i) _) (Real.exp_pos _).le)) _
  have h1q : 1 / q = (r - 1) / r := by rw [hqdef]; field_simp
  calc ∑ i, W i * (V i * P i ^ (1 / r)) = ∑ i, f i * g i :=
        Finset.sum_congr rfl fun i _ => hfg i
    _ ≤ _ := hH
    _ ≤ 1 * (∑ i, W i * (V i ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * S i))) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [one_mul, h1q]

/-- **Node `mart_holder_ex`** (frozen statement `CritFPTAS.SCProb.mart_holder_ex`, preceded by the
`may_assume` hypothesis `H_mart_nn` = the frozen statement of `SCProb.mart_nn` for this `α`).
Source (G8 S2): "Hence for every V ≥ 0 and r > 1: E[V ∏Y_j^{1/r}] ≤
(E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}." -/
theorem mart_holder_ex_proof
    (H_mart_nn : ∀ (κ : List α → α → ℝ), (∀ v a, 0 ≤ κ v a) → ∀ (Y : List α → α → ℝ)
      (A : List α → ℝ), (∀ v a, 0 ≤ Y v a) → ∀ (n : ℕ) (w : List α),
      (∀ u : List α, u.length < n →
        ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) →
      ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
        pathProd (fun v a => Y v a * Real.exp (-A v)) w)
    (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ)
    (hmean : ∀ v : List α, v.length < n → ∑ a, κ v a * Y v a ≤ Real.exp (A v))
    (V : List α → ℝ) (hV : ∀ v, 0 ≤ V v) {r : ℝ} (hr : 1 < r) :
    ex κ n [] (fun v => V v * pathProd Y v ^ (1 / r)) ≤
      ex κ n [] (fun v => V v ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * pathSum (fun v _ => A v) v)) ^ ((r - 1) / r) := by
  have hM := H_mart_nn κ hκ Y A hY n [] (fun u hu => by
    simp only [List.nil_append]; exact hmean u hu)
  rw [pathProd_nil, ex_eq_sum] at hM
  simp only [mart_holder_ex_pathProd_exp] at hM
  rw [ex_eq_sum, ex_eq_sum]
  exact mart_holder_ex_holder (fun u => exW κ n [] u)
    (fun u => pathProd Y ([] ++ List.ofFn u))
    (fun u => pathSum (fun v _ => A v) ([] ++ List.ofFn u))
    (fun u => V ([] ++ List.ofFn u))
    (mart_holder_ex_exW_nonneg κ hκ n []) (fun u => pathProd_nonneg hY _) (fun u => hV _) hM hr

/-- The node under the design-report naming convention (§12.2: theorem `<node>` in
`CritFPTAS.SCProb.N`); identical to `mart_holder_ex_proof`. -/
theorem mart_holder_ex
    (H_mart_nn : ∀ (κ : List α → α → ℝ), (∀ v a, 0 ≤ κ v a) → ∀ (Y : List α → α → ℝ)
      (A : List α → ℝ), (∀ v a, 0 ≤ Y v a) → ∀ (n : ℕ) (w : List α),
      (∀ u : List α, u.length < n →
        ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) →
      ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
        pathProd (fun v a => Y v a * Real.exp (-A v)) w)
    (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ)
    (hmean : ∀ v : List α, v.length < n → ∑ a, κ v a * Y v a ≤ Real.exp (A v))
    (V : List α → ℝ) (hV : ∀ v, 0 ≤ V v) {r : ℝ} (hr : 1 < r) :
    ex κ n [] (fun v => V v * pathProd Y v ^ (1 / r)) ≤
      ex κ n [] (fun v => V v ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * pathSum (fun v _ => A v) v)) ^ ((r - 1) / r) :=
  mart_holder_ex_proof H_mart_nn κ hκ Y A hY n hmean V hV hr

end CritFPTAS.SCProb.N
