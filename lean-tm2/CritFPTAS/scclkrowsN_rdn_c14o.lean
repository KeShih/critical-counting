import CritFPTAS.SCClkRowsRd
import CritFPTAS.IntegT14A2

/-!
# scclkrows plan-v2 node `rdn_c14o` ([C14-O]): proof (sorry-free)

Frozen statement: `SCClkRowsRdNodes.lean:46` (`N.rdn_c14o`, the proposition `RdC14oNode d` of
`SCClkRowsRd.lean` §N, with `RdC14oStmt`, `rdRo`); prover signature copied verbatim from
`frozen/scclkrows/plan2/PlanSigs2.lean:30` (node-file convention, design report §14.4): the frozen
binders, then the four `may_assume` hypotheses `(H_covpoint : CovPointStmt d)`,
`(H_covsum_row : CovSumRowStmt d)`, `(H_mrow_allLen : MrowAllLenStmt d)`,
`(H_intW_sq_le : IntWSqStmt d)`. Only `H_covpoint` and `H_covsum_row` are used
(`rdn_c14o_of` states the sharper implication); the other two are carried for the frozen
signature.

Source (clocks.md §5): "Remove the diagonal of `R_t`, obtaining `R_t^o`. On `𝓑` the off-diagonal
part of `∫_0^δ E R_tR_tᵀ dt = Y_0 − E Y_δ` has bounded operator norm by §2. The two cross terms
involving the diagonal of `R_t` and `R_t^o` have the same bound, since their off-diagonal entries
are the normalized covariances times bounded diagonal factors. Each diagonal entry of
`R_t^o(R_t^o)ᵀ` is bounded by the all-length Euclidean row bound of §2 after omitting endpoint
steps as in (C10). Thus (C14) holds with `R_t^o`."

## Proof (discrete, on the experiment `rdM` with `K = j+1` steps up to time `δ`)

Write `w_r = P(r) ε ≥ 0`, `R = rdR`, `R^o = rdRo` (`= rdn_c14o_Ro (rdM …)`, `rfl`).

1. **Expansion** (`rdn_c14o_sq_expand`, `rdn_c14o_swap`): the left side is
   `Σ_{x,y} f(x)f(y) G(x,y)` with `G(x,y) = Σ_k Σ_r w_r (R^oR^{oᵀ})(x,y)` (`rdn_c14o_Gagg`).
2. **Off the diagonal** (`rdn_c14o_offdiag`): for `x ≠ y`,
   `(R^oR^{oᵀ})(x,y) = (RRᵀ)(x,y) − R(x,x)R(y,x) − R(x,y)R(y,y)`.
   * `Σ_kΣ_r w_r (RRᵀ)(x,y) = Y_0(x,y) − E[Y_K(x,y)] + O(C_nε)` (`rd_c9_zero`, the discrete
     "`∫_0^δ E R_tR_tᵀ dt = Y_0 − E Y_δ`").
   * cross terms (`rdn_c14o_cross_le`): `|R(x,x)R(y,x)| ≤ |Y_r(y,x)|`, from `|C(x,x)| ≤ p(x)`
     ("the normalized covariances times bounded diagonal factors").
   * posterior entries (`rdn_c14o_postCov_eq`, `rdn_c14o_abs_Ymat_le`): for an independent
     announced set `A` and `x ≠ y`, `C_k(x,y) = a_k(x)a_k(y) N_{G[S−N[A]], a_k}(x,y)`
     (`postE_eq_hcE`, `rd_bridge`), so `|Y_k(x,y)| ≤ |N_{posterior}(x,y)|` with posterior
     activities `a_k ≤ a`; on the available set they equal `b(1−ε)^k ∈ [0,λ_c]`, so every
     posterior is an exterior model (`IsModel`, available set `⊆ T ⊆ V(H)`) and
     `H_covsum_row 1` bounds its row sums over `𝓑_1 ∖ {x}` by `C₁` (also at `r = []`, i.e. for
     `Y_0`). Hence the off-diagonal kernel `rdn_c14o_Kern` (symmetric, nonnegative) has row sums over
     `𝓑_1 ∖ {x}` at most `C₁ + C₁ + |V|C_nε + 2C₁ ≤ 4C₁ + 1` (`rdn_c14o_Kern_row`; `Σ_k ε ≤ δ ≤ 1`,
     `Σ_r P(r) = 1`).
3. **Diagonal** (`rdn_c14o_diag_le`, `rdn_c14o_diag_agg`): for `z ≠ x`,
   `R(x,z)² = (a_k(x)a_k(z)N(x,z))²/(a_x² p(z)) ≤ λK N(x,z)²` using the vacancy bound
   `p(z) ≥ a_k(z)/K` (`rd_occ_lower`, `K = (1+λ)^{d+1}+λ`, `λ = max 1 λ_c`); the second clause of
   `H_covpoint` (`Σ_{z≠x} N(x,z)² ≤ C₂`, the Euclidean row bound of §2 at every posterior
   model) gives `G(x,x) ∈ [0, λKC₂]`. (This replaces the hint's route through
   `rd_R_paths_le` + `mrow_allLen`: `covpoint` already packages that row bound.)
4. **Schur** (`rdn_c14o_schur`) on `𝓑_1 × 𝓑_1` with the symmetric kernel
   `Kb = diag λKC₂ + rdn_c14o_Kern`; `j₀ = ⌈2|T| + C_n|V|⌉₊` makes `2|T|ε ≤ 1` and `C_nε|V| ≤ 1`.

Constant: `C = λKC₂ + 4C₁ + 1` (fixed after `δ`, before every instance; in fact independent of
`δ`), `δ₀ = 1`.

## Reuse (REUSE FIRST)

`SCClkRowsRd`: `rdM`, `rdA`, `rdR`, `rdRo`, `rdM_valid`, `rdM_Keps`, `rd_amin`, `rd_amax`,
`rd_c9_zero`, `rdCn`, `rd_bridge`, `rd_ncov_congr`, `rd_postMean_avail`, `rd_occ_lower`,
`row_disc_postMean_mem`, `row_disc_abs_postCov_le`. Root `SCClock`: `ClockData.{postE_eq_hcE,
actK_nonneg, mem_avail, annSet_valid, recordProb_nonneg, sum_recordProb}`, `C9.{Ymat, postCov_symm}`,
`hcE_const`, `hcOcc_of_notMem`, `mem_indepSets`, `empty_mem_indepSets`; `SCGen.occf_eq_hcOcc`;
`DirectedProblem.GS_degree_le`. Mathlib: `Finset.sum_mul_sum`, `Finset.sum_comm`,
`Finset.add_sum_erase`, `Finset.sum_subset`, `Finset.ne_of_mem_erase`, `two_mul_le_add_sq`,
`Real.sq_sqrt`, `Nat.le_ceil`. Root `I14.schur_bound` (`IntegT14A2`, the Schur test) for step 4.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix

section c14o

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Generic objects -/

/-- `R^o_r` of a generic clock experiment (`rdRo` is `rdn_c14o_Ro (rdM …)` by definition). -/
def rdn_c14o_Ro (M : SCClock.ClockData V) (r : List (Finset V)) : Matrix V V ℝ := fun x z =>
  if x = z then 0 else rdR M r x z

theorem rdn_c14o_rdRo_eq (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ)
    (δ : ℝ) (j : ℕ) (r : List (Finset V)) :
    rdRo G T b δ j r = rdn_c14o_Ro (rdM G T b δ j) r := rfl

/-- The aggregated `Σ_k Σ_r P(r) ε (R^oR^{oᵀ})(x,y)`. -/
def rdn_c14o_Gagg (M : SCClock.ClockData V) (K : ℕ) (x y : V) : ℝ :=
  ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε * ∑ z, rdn_c14o_Ro M r x z * rdn_c14o_Ro M r y z

/-- The off-diagonal kernel: `|Y_0| + E|Y_K| + e + Σ_kΣ_r P(r)ε(|Y_r(y,x)| + |Y_r(x,y)|)`. -/
def rdn_c14o_Kern (M : SCClock.ClockData V) (K : ℕ) (e : ℝ) (x y : V) : ℝ :=
  |SCClock.C9.Ymat M ∅ 0 x y| +
    ∑ r ∈ M.recs K, M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K x y| + e +
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      (|SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
        |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|)

/-- The full Schur kernel: `C_D` on the diagonal, `rdn_c14o_Kern` off it. -/
def rdn_c14o_Kb (M : SCClock.ClockData V) (K : ℕ) (e CD : ℝ) (x y : V) : ℝ :=
  if x = y then CD else rdn_c14o_Kern M K e x y

/-! ### Algebra -/

theorem rdn_c14o_sq_expand (Ro : Matrix V V ℝ) (f : V → ℝ) :
    ∑ z, (∑ x, Ro x z * f x) ^ 2 = ∑ x, ∑ y, f x * f y * ∑ z, Ro x z * Ro y z := by
  calc ∑ z, (∑ x, Ro x z * f x) ^ 2 = ∑ z, ∑ x, ∑ y, f x * f y * (Ro x z * Ro y z) := by
        refine sum_congr rfl fun z _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ z, ∑ y, f x * f y * (Ro x z * Ro y z) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, f x * f y * (Ro x z * Ro y z) := sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_sum]

theorem rdn_c14o_swap {ι ρ : Type*} (s : Finset ι) (t : ι → Finset ρ) (g : ι → ρ → V → V → ℝ) :
    ∑ k ∈ s, ∑ r ∈ t k, ∑ x, ∑ y, g k r x y = ∑ x, ∑ y, ∑ k ∈ s, ∑ r ∈ t k, g k r x y := by
  calc ∑ k ∈ s, ∑ r ∈ t k, ∑ x, ∑ y, g k r x y
      = ∑ k ∈ s, ∑ x, ∑ y, ∑ r ∈ t k, g k r x y := by
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ k ∈ s, ∑ y, ∑ r ∈ t k, g k r x y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ k ∈ s, ∑ r ∈ t k, g k r x y :=
        sum_congr rfl fun x _ => Finset.sum_comm

/-- Off the diagonal, removing the diagonal of `R` removes exactly the two cross terms. -/
theorem rdn_c14o_offdiag (R : Matrix V V ℝ) {x y : V} (hxy : x ≠ y) :
    ∑ z, (if x = z then 0 else R x z) * (if y = z then 0 else R y z) =
      (R * Rᵀ) x y - (R x x * R y x + R x y * R y y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have h : ∀ z, (if x = z then 0 else R x z) * (if y = z then 0 else R y z) =
      R x z * R y z - ((if x = z then R x x * R y x else 0) +
        (if y = z then R x y * R y y else 0)) := by
    intro z
    by_cases hx : x = z
    · subst hx; simp [Ne.symm hxy]
    · by_cases hy : y = z
      · subst hy; simp [hx]
      · simp [hx, hy]
  rw [sum_congr rfl fun z _ => h z, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp

/-- The kernel restricted to `B × B`. -/
def rdn_c14o_restr (B : Finset V) (Kb : V → V → ℝ) (u v : V) : ℝ :=
  if u ∈ B ∧ v ∈ B then Kb u v else 0

/-- Schur test on `B × B` for a nonnegative symmetric kernel: the root Schur bound
`I14.schur_bound` (`IntegT14A2`) applied to the kernel restricted to `B × B` (`rdn_c14o_restr`) and to
`|f|`. -/
theorem rdn_c14o_schur (B : Finset V) (f : V → ℝ) (hf : ∀ x, x ∉ B → f x = 0)
    (Kb : V → V → ℝ) (hK0 : ∀ x y, 0 ≤ Kb x y) (hsym : ∀ x y, Kb x y = Kb y x) {R : ℝ}
    (hR : 0 ≤ R) (hrow : ∀ x ∈ B, ∑ y ∈ B, Kb x y ≤ R) :
    ∑ x, ∑ y, |f x| * |f y| * Kb x y ≤ R * ∑ x, f x ^ 2 := by
  have hK'0 : ∀ u v, 0 ≤ rdn_c14o_restr B Kb u v := fun u v => by
    unfold rdn_c14o_restr; split_ifs
    · exact hK0 u v
    · exact le_rfl
  have hrow' : ∀ u, ∑ v, rdn_c14o_restr B Kb u v ≤ R := by
    intro u
    by_cases hu : u ∈ B
    · calc ∑ v, rdn_c14o_restr B Kb u v = ∑ v ∈ B, Kb u v := by
            rw [← sum_subset (subset_univ B) (fun v _ hv => by
              unfold rdn_c14o_restr; rw [if_neg (fun h => hv h.2)])]
            exact sum_congr rfl fun v hv => by unfold rdn_c14o_restr; rw [if_pos ⟨hu, hv⟩]
        _ ≤ R := hrow u hu
    · rw [sum_eq_zero fun v _ => by unfold rdn_c14o_restr; rw [if_neg (fun h => hu h.1)]]
      exact hR
  have hcol' : ∀ v, ∑ u, rdn_c14o_restr B Kb u v ≤ R := by
    intro v
    by_cases hv : v ∈ B
    · calc ∑ u, rdn_c14o_restr B Kb u v = ∑ u ∈ B, Kb v u := by
            rw [← sum_subset (subset_univ B) (fun u _ hu => by
              unfold rdn_c14o_restr; rw [if_neg (fun h => hu h.1)])]
            exact sum_congr rfl fun u hu => by
              unfold rdn_c14o_restr; rw [if_pos ⟨hu, hv⟩, hsym]
        _ ≤ R := hrow v hv
    · rw [sum_eq_zero fun u _ => by unfold rdn_c14o_restr; rw [if_neg (fun h => hv h.2)]]
      exact hR
  have hsq : ∑ w, |f w| ^ 2 = ∑ w, f w ^ 2 := sum_congr rfl fun w _ => sq_abs _
  calc ∑ x, ∑ y, |f x| * |f y| * Kb x y
      = ∑ u, ∑ v, |f u| * rdn_c14o_restr B Kb u v * |f v| := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        unfold rdn_c14o_restr
        by_cases hxy : x ∈ B ∧ y ∈ B
        · rw [if_pos hxy]; ring
        · rw [if_neg hxy]
          rcases not_and_or.mp hxy with hx | hy
          · rw [hf x hx]; simp
          · rw [hf y hy]; simp
    _ ≤ R * Real.sqrt (∑ w, |f w| ^ 2) * Real.sqrt (∑ w, |f w| ^ 2) :=
        I14.schur_bound (rdn_c14o_restr B Kb) R hK'0 hrow' hcol' (fun w => |f w|) (fun w => |f w|)
          (fun w => abs_nonneg _) (fun w => abs_nonneg _)
    _ = R * ∑ x, f x ^ 2 := by
        rw [mul_assoc, Real.mul_self_sqrt (sum_nonneg fun w _ => sq_nonneg _), hsq]

/-! ### Record averages -/

theorem rdn_c14o_avg {M : SCClock.ClockData V} (hM : M.Valid) (k : ℕ) (g : List (Finset V) → ℝ)
    {C : ℝ} (hg : ∀ r, M.recordProb r ≠ 0 → g r ≤ C) :
    ∑ r ∈ M.recs k, M.recordProb r * g r ≤ C := by
  calc ∑ r ∈ M.recs k, M.recordProb r * g r ≤ ∑ r ∈ M.recs k, M.recordProb r * C := by
        refine sum_le_sum fun r _ => ?_
        by_cases h : M.recordProb r = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hg r h) (SCClock.ClockData.recordProb_nonneg hM r)
    _ = C := by rw [← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]

theorem rdn_c14o_tavg {M : SCClock.ClockData V} (hM : M.Valid) (K : ℕ)
    (hKε : (K : ℝ) * M.ε ≤ 1) (g : ℕ → List (Finset V) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k r, M.recordProb r ≠ 0 → g k r ≤ C) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε * g k r ≤ C := by
  calc ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε * g k r
      = ∑ k ∈ range K, M.ε * ∑ r ∈ M.recs k, M.recordProb r * g k r := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by ring
    _ ≤ ∑ k ∈ range K, M.ε * C :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (rdn_c14o_avg hM k (g k) (hg k))
          hM.eps_nonneg
    _ = ((K : ℝ) * M.ε) * C := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ C := mul_le_of_le_one_left hC hKε

/-! ### Posterior covariances and the cross terms -/

theorem rdn_c14o_actK_le {M : SCClock.ClockData V} (hM : M.Valid) (k : ℕ) (v : V) :
    M.actK k v ≤ M.a v := by
  have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
  have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  unfold SCClock.ClockData.actK
  split_ifs
  · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
      _ = M.a v := mul_one _
  · exact le_rfl

theorem rdn_c14o_hcE_occ_zero (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ)
    {S : Finset V} {x : V} (hx : x ∉ S) (g : Finset V → ℝ) :
    SCClock.hcE G c S (fun J => SCClock.occ x J * g J) = 0 := by
  unfold SCClock.hcE
  rw [sum_eq_zero fun J hJ => ?_, zero_div]
  have hxJ : x ∉ J := fun h => hx ((SCClock.mem_indepSets.mp hJ).1 h)
  simp [SCClock.occ, hxJ]

theorem rdn_c14o_hcCov_zero_left (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ)
    {S : Finset V} {x : V} (hx : x ∉ S) (g : Finset V → ℝ) :
    SCClock.hcCov G c S (SCClock.occ x) g = 0 := by
  unfold SCClock.hcCov
  rw [rdn_c14o_hcE_occ_zero G c hx g,
    show SCClock.hcE G c S (SCClock.occ x) = 0 from SCClock.hcOcc_of_notMem (G := G) c hx]
  ring

theorem rdn_c14o_hcCov_zero_right (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ)
    {S : Finset V} {y : V} (hy : y ∉ S) (g : Finset V → ℝ) :
    SCClock.hcCov G c S g (SCClock.occ y) = 0 := by
  unfold SCClock.hcCov
  have h1 : SCClock.hcE G c S (fun J => g J * SCClock.occ y J) = 0 := by
    rw [show (fun J => g J * SCClock.occ y J) = (fun J => SCClock.occ y J * g J) from
      funext fun J => mul_comm _ _]
    exact rdn_c14o_hcE_occ_zero G c hy g
  rw [h1, show SCClock.hcE G c S (SCClock.occ y) = 0 from SCClock.hcOcc_of_notMem (G := G) c hy]
  ring

/-- **Posterior covariance = posterior normalized covariance times activities**: for an
independent announced set `A` and `x ≠ y`, `C_k(x,y) = a_k(x) a_k(y) N_{G[S−N[A]], a_k}(x,y)`
(clocks.md §2 "remove the announcing vertices and their neighbors … On the available graph the
activities are multiplied by `e^{-t}`"). -/
theorem rdn_c14o_postCov_eq {M : SCClock.ClockData V} (hM : M.Valid) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) {x y : V} (hxy : x ≠ y) :
    M.postCov A k x y = M.actK k x * M.actK k y * ncov M.G (M.actK k) (M.avail A) x y := by
  have hc : ∀ v, 0 ≤ M.actK k v := SCClock.ClockData.actK_nonneg hM k
  unfold SCClock.ClockData.postCov SCClock.ClockData.postMean
  rw [SCClock.ClockData.postE_eq_hcE hM hA k, SCClock.ClockData.postE_eq_hcE hM hA k,
    SCClock.ClockData.postE_eq_hcE hM hA k]
  by_cases hxA : x ∈ A
  · have h1 : ∀ J : Finset V, SCClock.occ x (A ∪ J) = 1 := fun J => by
      unfold SCClock.occ; rw [if_pos (mem_union_left _ hxA)]
    have hxS : x ∉ M.avail A := fun h => (SCClock.ClockData.mem_avail.mp h).2.1 hxA
    have h0 : ncov M.G (M.actK k) (M.avail A) x y = 0 := by
      unfold ncov; rw [if_neg (fun h => hxS h.1)]
    simp [h1, SCClock.hcE_const hc, h0]
  · by_cases hyA : y ∈ A
    · have h1 : ∀ J : Finset V, SCClock.occ y (A ∪ J) = 1 := fun J => by
        unfold SCClock.occ; rw [if_pos (mem_union_left _ hyA)]
      have hyS : y ∉ M.avail A := fun h => (SCClock.ClockData.mem_avail.mp h).2.1 hyA
      have h0 : ncov M.G (M.actK k) (M.avail A) x y = 0 := by
        unfold ncov; rw [if_neg (fun h => hyS h.2.1)]
      simp [h1, SCClock.hcE_const hc, h0]
    · have hx' : ∀ J : Finset V, SCClock.occ x (A ∪ J) = SCClock.occ x J := fun J => by
        unfold SCClock.occ; simp [mem_union, hxA]
      have hy' : ∀ J : Finset V, SCClock.occ y (A ∪ J) = SCClock.occ y J := fun J => by
        unfold SCClock.occ; simp [mem_union, hyA]
      simp only [hx', hy']
      change SCClock.hcCov M.G (M.actK k) (M.avail A) (SCClock.occ x) (SCClock.occ y) = _
      by_cases hxS : x ∈ M.avail A
      · by_cases hyS : y ∈ M.avail A
        · exact (rd_bridge hc hxS hyS hxy).symm
        · have h0 : ncov M.G (M.actK k) (M.avail A) x y = 0 := by
            unfold ncov; rw [if_neg (fun h => hyS h.2.1)]
          rw [h0, mul_zero, rdn_c14o_hcCov_zero_right M.G _ hyS]
      · have h0 : ncov M.G (M.actK k) (M.avail A) x y = 0 := by
          unfold ncov; rw [if_neg (fun h => hxS h.1)]
        rw [h0, mul_zero, rdn_c14o_hcCov_zero_left M.G _ hxS]

theorem rdn_c14o_Ymat_symm (M : SCClock.ClockData V) (A : Finset V) (k : ℕ) (x y : V) :
    SCClock.C9.Ymat M A k x y = SCClock.C9.Ymat M A k y x := by
  unfold SCClock.C9.Ymat
  rw [SCClock.C9.postCov_symm (M := M) A k x y, mul_comm (M.a x)]

/-- Off the diagonal the posterior `Y` is dominated by the posterior normalized covariance. -/
theorem rdn_c14o_abs_Ymat_le {M : SCClock.ClockData V} (hM : M.Valid) (hapos : ∀ v, 0 < M.a v)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {x y : V} (hxy : x ≠ y) :
    |SCClock.C9.Ymat M A k x y| ≤ |ncov M.G (M.actK k) (M.avail A) x y| := by
  unfold SCClock.C9.Ymat
  rw [rdn_c14o_postCov_eq hM hA k hxy]
  have hcx := SCClock.ClockData.actK_nonneg hM k x
  have hcy := SCClock.ClockData.actK_nonneg hM k y
  have hcx' := rdn_c14o_actK_le hM k x
  have hcy' := rdn_c14o_actK_le hM k y
  have hax := hapos x
  have hay := hapos y
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hcx, abs_of_nonneg hcy, abs_of_pos (mul_pos hax hay),
    div_le_iff₀ (mul_pos hax hay)]
  have hn := abs_nonneg (ncov M.G (M.actK k) (M.avail A) x y)
  have : M.actK k x * M.actK k y ≤ M.a x * M.a y := mul_le_mul hcx' hcy' hcy hax.le
  nlinarith

/-- **Cross terms**: `|R(u,u) R(v,u)| ≤ |Y(v,u)|`, since `|C(u,u)| ≤ p(u)` (clocks.md §5 "their
off-diagonal entries are the normalized covariances times bounded diagonal factors"). Valid for
every record. -/
theorem rdn_c14o_cross_le {M : SCClock.ClockData V} (hM : M.Valid) (hapos : ∀ v, 0 < M.a v)
    (r : List (Finset V)) (u v : V) :
    |rdR M r u u * rdR M r v u| ≤ |SCClock.C9.Ymat M (SCClock.annSet r) r.length v u| := by
  unfold rdR SCClock.C9.Ymat
  by_cases hu : u ∈ M.B
  · rw [if_pos hu, if_pos hu]
    have hp0 : 0 ≤ M.postMean (SCClock.annSet r) r.length u :=
      (row_disc_postMean_mem hM (SCClock.annSet r) r.length u).1
    rcases hp0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero]; simp
    · have hs : Real.sqrt (M.postMean (SCClock.annSet r) r.length u) *
          Real.sqrt (M.postMean (SCClock.annSet r) r.length u) =
          M.postMean (SCClock.annSet r) r.length u := Real.mul_self_sqrt hp0
      have hau := hapos u
      have hav := hapos v
      have hC := row_disc_abs_postCov_le hM (SCClock.annSet r) r.length u u
      rw [div_mul_div_comm, abs_div, abs_div, abs_mul,
        show M.a u * Real.sqrt (M.postMean (SCClock.annSet r) r.length u) *
            (M.a v * Real.sqrt (M.postMean (SCClock.annSet r) r.length u)) =
          (M.a u * M.a v) * (Real.sqrt (M.postMean (SCClock.annSet r) r.length u) *
            Real.sqrt (M.postMean (SCClock.annSet r) r.length u)) by ring,
        hs, abs_of_pos (mul_pos (mul_pos hau hav) hpos), abs_of_pos (mul_pos hav hau),
        div_le_div_iff₀ (mul_pos (mul_pos hau hav) hpos) (mul_pos hav hau)]
      have hn := abs_nonneg (M.postCov (SCClock.annSet r) r.length v u)
      calc |M.postCov (SCClock.annSet r) r.length u u| *
            |M.postCov (SCClock.annSet r) r.length v u| * (M.a v * M.a u)
          ≤ M.postMean (SCClock.annSet r) r.length u *
            |M.postCov (SCClock.annSet r) r.length v u| * (M.a v * M.a u) := by
            gcongr
        _ = |M.postCov (SCClock.annSet r) r.length v u| *
            (M.a u * M.a v * M.postMean (SCClock.annSet r) r.length u) := by ring
  · rw [if_neg hu, zero_mul, abs_zero]; exact abs_nonneg _

/-- **Diagonal of `R^o(R^o)ᵀ`, entrywise** (clocks.md (C10) "a path to `z` … `√a_z W`", here
through the vacancy bound): for `z ≠ x` and an independent announced set,
`R(x,z)² ≤ λK N_{posterior}(x,z)²`. -/
theorem rdn_c14o_diag_le {d : ℕ} {M : SCClock.ClockData V} (hM : M.Valid)
    (hapos : ∀ v, 0 < M.a v) (hdeg : ∀ v, M.G.degree v ≤ d + 1) {lam : ℝ}
    (hal : ∀ v, M.a v ≤ lam) (r : List (Finset V))
    (hA : SCClock.annSet r ∈ indepSets M.G M.S) {x z : V} (hxz : x ≠ z) :
    rdR M r x z ^ 2 ≤ lam * ((1 + lam) ^ (d + 1) + lam) *
      ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z ^ 2 := by
  unfold rdR
  have hc0 : ∀ v, 0 ≤ M.actK r.length v := SCClock.ClockData.actK_nonneg hM r.length
  have hcl : ∀ v, M.actK r.length v ≤ lam := fun v => (rdn_c14o_actK_le hM r.length v).trans (hal v)
  have hlam : 0 ≤ lam := (hc0 x).trans (hcl x)
  have hKv : 0 < (1 + lam) ^ (d + 1) + lam := by positivity
  have hRHS : 0 ≤ lam * ((1 + lam) ^ (d + 1) + lam) *
      ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z ^ 2 := by positivity
  by_cases hzB : z ∈ M.B
  · rw [if_pos hzB, rdn_c14o_postCov_eq hM hA r.length hxz]
    by_cases hzS : z ∈ M.avail (SCClock.annSet r)
    · have hp0 : 0 ≤ M.postMean (SCClock.annSet r) r.length z :=
        (row_disc_postMean_mem hM (SCClock.annSet r) r.length z).1
      rcases hp0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.sqrt_zero, mul_zero, div_zero]; simpa using hRHS
      · have hpz : M.postMean (SCClock.annSet r) r.length z =
            SCGen.occf M.G (M.actK r.length) (M.avail (SCClock.annSet r)) z := by
          rcases rd_postMean_avail hM (SCClock.annSet r) r.length hzS with h | h
          · exact absurd h hpos.ne'
          · exact h
        have hlow : M.actK r.length z / ((1 + lam) ^ (d + 1) + lam) ≤
            M.postMean (SCClock.annSet r) r.length z := by
          rw [hpz, SCGen.occf_eq_hcOcc]; exact rd_occ_lower M.G hdeg hc0 hcl hzS
        have hczp : M.actK r.length z ≤
            ((1 + lam) ^ (d + 1) + lam) * M.postMean (SCClock.annSet r) r.length z := by
          rw [div_le_iff₀ hKv] at hlow; linarith
        have hax := hapos x
        rw [div_pow, mul_pow (M.a x), Real.sq_sqrt hp0, div_le_iff₀ (by positivity)]
        have hcx : M.actK r.length x ≤ M.a x := rdn_c14o_actK_le hM r.length x
        have h1 : M.actK r.length x ^ 2 ≤ M.a x ^ 2 := pow_le_pow_left₀ (hc0 x) hcx 2
        have h2 : M.actK r.length z ^ 2 ≤
            lam * ((1 + lam) ^ (d + 1) + lam) * M.postMean (SCClock.annSet r) r.length z := by
          nlinarith [hc0 z, hcl z]
        have hn2 := sq_nonneg (ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z)
        calc (M.actK r.length x * M.actK r.length z *
              ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z) ^ 2
            = M.actK r.length x ^ 2 * M.actK r.length z ^ 2 *
              ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z ^ 2 := by ring
          _ ≤ M.a x ^ 2 * (lam * ((1 + lam) ^ (d + 1) + lam) *
                M.postMean (SCClock.annSet r) r.length z) *
              ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z ^ 2 := by
              gcongr
          _ = _ := by ring
    · have h0 : ncov M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x z = 0 := by
        unfold ncov; rw [if_neg (fun h => hzS h.2.1)]
      rw [h0]; simp
  · rw [if_neg hzB]; simpa using hRHS

/-! ### The aggregated bounds -/

theorem rdn_c14o_Kern_symm (M : SCClock.ClockData V) (K : ℕ) (e : ℝ) (x y : V) :
    rdn_c14o_Kern M K e x y = rdn_c14o_Kern M K e y x := by
  unfold rdn_c14o_Kern
  have e1 : |SCClock.C9.Ymat M ∅ 0 x y| = |SCClock.C9.Ymat M ∅ 0 y x| := by
    rw [rdn_c14o_Ymat_symm]
  have e2 : ∑ r ∈ M.recs K, M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K x y| =
      ∑ r ∈ M.recs K, M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K y x| :=
    sum_congr rfl fun r _ => by rw [rdn_c14o_Ymat_symm]
  have e4 : ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      (|SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
        |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|) =
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      (|SCClock.C9.Ymat M (SCClock.annSet r) r.length x y| +
        |SCClock.C9.Ymat M (SCClock.annSet r) r.length y x|) :=
    sum_congr rfl fun k _ => sum_congr rfl fun r _ => by rw [add_comm]
  rw [e1, e2, e4]

theorem rdn_c14o_Kern_nonneg {M : SCClock.ClockData V} (hM : M.Valid) (K : ℕ) {e : ℝ} (he : 0 ≤ e)
    (x y : V) : 0 ≤ rdn_c14o_Kern M K e x y := by
  unfold rdn_c14o_Kern
  have hP := SCClock.ClockData.recordProb_nonneg hM
  have hε := hM.eps_nonneg
  refine add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) ?_) he) ?_
  · exact sum_nonneg fun r _ => mul_nonneg (hP r) (abs_nonneg _)
  · exact sum_nonneg fun k _ => sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (hP r) hε) (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Row sums of the off-diagonal kernel over `B ∖ {x}`. -/
theorem rdn_c14o_Kern_row {M : SCClock.ClockData V} (hM : M.Valid) {K : ℕ} (hKε : (K : ℝ) * M.ε ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (he1 : e * (Fintype.card V : ℝ) ≤ 1) (B : Finset V) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hrow : ∀ A ∈ indepSets M.G M.S, ∀ (k : ℕ) (x : V),
      ∑ y ∈ B.erase x, |SCClock.C9.Ymat M A k x y| ≤ C₁) (x : V) :
    ∑ y ∈ B.erase x, rdn_c14o_Kern M K e x y ≤ 4 * C₁ + 1 := by
  have hcol : ∀ A ∈ indepSets M.G M.S, ∀ k : ℕ,
      ∑ y ∈ B.erase x, |SCClock.C9.Ymat M A k y x| ≤ C₁ := fun A hA k =>
    (le_of_eq (sum_congr rfl fun y _ => by rw [rdn_c14o_Ymat_symm])).trans (hrow A hA k x)
  unfold rdn_c14o_Kern
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have h1 : ∑ y ∈ B.erase x, |SCClock.C9.Ymat M ∅ 0 x y| ≤ C₁ :=
    hrow ∅ (SCClock.empty_mem_indepSets _) 0 x
  have h2 : ∑ y ∈ B.erase x, ∑ r ∈ M.recs K,
      M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K x y| ≤ C₁ := by
    rw [Finset.sum_comm]
    calc ∑ r ∈ M.recs K, ∑ y ∈ B.erase x,
          M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K x y|
        = ∑ r ∈ M.recs K, M.recordProb r *
          ∑ y ∈ B.erase x, |SCClock.C9.Ymat M (SCClock.annSet r) K x y| :=
          sum_congr rfl fun r _ => by rw [mul_sum]
      _ ≤ C₁ := rdn_c14o_avg hM K _ fun r hr =>
          hrow _ (SCClock.ClockData.annSet_valid hM hr).1 K x
  have h3 : ∑ y ∈ B.erase x, e ≤ 1 := by
    rw [sum_const, nsmul_eq_mul]
    have hc : (((B.erase x).card : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    nlinarith
  have h4 : ∑ y ∈ B.erase x, ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      (|SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
        |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|) ≤ 2 * C₁ := by
    rw [Finset.sum_comm]
    calc ∑ k ∈ range K, ∑ y ∈ B.erase x, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          (|SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
            |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|)
        = ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          (∑ y ∈ B.erase x, |SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
            ∑ y ∈ B.erase x, |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|) := by
          refine sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact sum_congr rfl fun r _ => by rw [← sum_add_distrib, mul_sum]
      _ ≤ 2 * C₁ := rdn_c14o_tavg hM K hKε _ (by linarith) fun k r hr => by
          have hv := (SCClock.ClockData.annSet_valid hM hr).1
          linarith [hcol _ hv r.length, hrow _ hv r.length x]
  linarith

/-- The aggregated diagonal entry is in `[0, C_D]`. -/
theorem rdn_c14o_diag_agg {M : SCClock.ClockData V} (hM : M.Valid) {K : ℕ}
    (hKε : (K : ℝ) * M.ε ≤ 1) {CD : ℝ} (hCD : 0 ≤ CD)
    (hdiag : ∀ r, SCClock.annSet r ∈ indepSets M.G M.S → ∀ x, ∑ z, rdn_c14o_Ro M r x z ^ 2 ≤ CD)
    (x : V) : |rdn_c14o_Gagg M K x x| ≤ CD := by
  unfold rdn_c14o_Gagg
  have h0 : 0 ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k,
      M.recordProb r * M.ε * ∑ z, rdn_c14o_Ro M r x z * rdn_c14o_Ro M r x z :=
    sum_nonneg fun k _ => sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hM.eps_nonneg)
        (sum_nonneg fun z _ => mul_self_nonneg _)
  rw [abs_of_nonneg h0]
  refine rdn_c14o_tavg hM K hKε (fun _ r => ∑ z, rdn_c14o_Ro M r x z * rdn_c14o_Ro M r x z) hCD
    fun k r hr => ?_
  have h := hdiag r (SCClock.ClockData.annSet_valid hM hr).1 x
  simpa only [sq] using h

/-- The aggregated off-diagonal entry is dominated by the kernel (from `rd_c9_zero`, the cross
terms `rdn_c14o_cross_le`). -/
theorem rdn_c14o_off_le {M : SCClock.ClockData V} (hM : M.Valid) (hapos : ∀ v, 0 < M.a v)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ v, amin ≤ M.a v) {K : ℕ} (hKε : (K : ℝ) * M.ε ≤ 1) {x y : V} (hxy : x ≠ y) :
    |rdn_c14o_Gagg M K x y| ≤ rdn_c14o_Kern M K (rdCn (Fintype.card V : ℝ) amin 0 * M.ε) x y := by
  have hc9 := rd_c9_zero hM hεn hamin ha hKε x y
  have hP := SCClock.ClockData.recordProb_nonneg hM
  have hsplit : rdn_c14o_Gagg M K x y =
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * (M.ε * (rdR M r * (rdR M r)ᵀ) x y) -
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        (rdR M r x x * rdR M r y x + rdR M r x y * rdR M r y y) := by
    unfold rdn_c14o_Gagg
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    have h := rdn_c14o_offdiag (rdR M r) hxy
    simp only [rdn_c14o_Ro]
    rw [h]; ring
  have hT : |∑ r ∈ M.recs K, M.recordProb r * SCClock.C9.Ymat M (SCClock.annSet r) K x y| ≤
      ∑ r ∈ M.recs K, M.recordProb r * |SCClock.C9.Ymat M (SCClock.annSet r) K x y| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_))
    rw [abs_mul, abs_of_nonneg (hP r)]
  have hX : |∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        (rdR M r x x * rdR M r y x + rdR M r x y * rdR M r y y)| ≤
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        (|SCClock.C9.Ymat M (SCClock.annSet r) r.length y x| +
          |SCClock.C9.Ymat M (SCClock.annSet r) r.length x y|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_))
    have hw : 0 ≤ M.recordProb r * M.ε := mul_nonneg (hP r) hM.eps_nonneg
    rw [abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (rdn_c14o_cross_le hM hapos r x y) ?_)) hw
    rw [mul_comm (rdR M r x y)]
    exact rdn_c14o_cross_le hM hapos r y x
  rw [hsplit]
  unfold rdn_c14o_Kern
  set Tm := ∑ r ∈ M.recs K, M.recordProb r * SCClock.C9.Ymat M (SCClock.annSet r) K x y
  set Y0 := SCClock.C9.Ymat M ∅ 0 x y
  set Q := ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * (M.ε * (rdR M r * (rdR M r)ᵀ) x y)
  set X2 := ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
    (rdR M r x x * rdR M r y x + rdR M r x y * rdR M r y y)
  have h := abs_le.mp hc9
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le Tm, le_abs_self Tm, neg_abs_le Y0, le_abs_self Y0, neg_abs_le X2,
      le_abs_self X2]

/-- **The core inequality** for a generic clock experiment: with the posterior row bound
`hrow` (`C₁`) and the diagonal bound `hdiag` (`C_D`), the time-summed squared norm of
`(R^o)ᵀf` is at most `(C_D + 4C₁ + 1)‖f‖²` for `f` supported in `B`. -/
theorem rdn_c14o_core {M : SCClock.ClockData V} (hM : M.Valid) (hapos : ∀ v, 0 < M.a v)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ v, amin ≤ M.a v) {K : ℕ} (hKε : (K : ℝ) * M.ε ≤ 1)
    (hCn : rdCn (Fintype.card V : ℝ) amin 0 * M.ε * (Fintype.card V : ℝ) ≤ 1)
    (B : Finset V) {C₁ CD : ℝ} (hC₁ : 0 ≤ C₁) (hCD : 0 ≤ CD)
    (hrow : ∀ A ∈ indepSets M.G M.S, ∀ (k : ℕ) (x : V),
      ∑ y ∈ B.erase x, |SCClock.C9.Ymat M A k x y| ≤ C₁)
    (hdiag : ∀ r, SCClock.annSet r ∈ indepSets M.G M.S → ∀ x, ∑ z, rdn_c14o_Ro M r x z ^ 2 ≤ CD)
    (f : V → ℝ) (hf : ∀ x, x ∉ B → f x = 0) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, (∑ x, rdn_c14o_Ro M r x z * f x) ^ 2 ≤
      (CD + (4 * C₁ + 1)) * ∑ x, f x ^ 2 := by
  set e := rdCn (Fintype.card V : ℝ) amin 0 * M.ε with he_def
  have hCn0 : 0 ≤ rdCn (Fintype.card V : ℝ) amin 0 := by unfold rdCn; positivity
  have he : 0 ≤ e := mul_nonneg hCn0 hM.eps_nonneg
  have hexp : ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, (∑ x, rdn_c14o_Ro M r x z * f x) ^ 2 =
      ∑ x, ∑ y, f x * f y * rdn_c14o_Gagg M K x y := by
    calc ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          ∑ z, (∑ x, rdn_c14o_Ro M r x z * f x) ^ 2
        = ∑ k ∈ range K, ∑ r ∈ M.recs k, ∑ x, ∑ y,
          M.recordProb r * M.ε * (f x * f y * ∑ z, rdn_c14o_Ro M r x z * rdn_c14o_Ro M r y z) := by
          refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
          rw [rdn_c14o_sq_expand, mul_sum]
          exact sum_congr rfl fun x _ => by rw [mul_sum]
      _ = ∑ x, ∑ y, ∑ k ∈ range K, ∑ r ∈ M.recs k,
          M.recordProb r * M.ε * (f x * f y * ∑ z, rdn_c14o_Ro M r x z * rdn_c14o_Ro M r y z) :=
          rdn_c14o_swap _ _ _
      _ = ∑ x, ∑ y, f x * f y * rdn_c14o_Gagg M K x y := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          unfold rdn_c14o_Gagg
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by ring
  have hpt : ∀ x y, f x * f y * rdn_c14o_Gagg M K x y ≤ |f x| * |f y| * rdn_c14o_Kb M K e CD x y := by
    intro x y
    have hG : |rdn_c14o_Gagg M K x y| ≤ rdn_c14o_Kb M K e CD x y := by
      unfold rdn_c14o_Kb
      by_cases h : x = y
      · subst h; rw [if_pos rfl]; exact rdn_c14o_diag_agg hM hKε hCD hdiag x
      · rw [if_neg h]; exact rdn_c14o_off_le hM hapos hεn hamin ha hKε h
    calc f x * f y * rdn_c14o_Gagg M K x y ≤ |f x * f y * rdn_c14o_Gagg M K x y| := le_abs_self _
      _ = |f x| * |f y| * |rdn_c14o_Gagg M K x y| := by rw [abs_mul, abs_mul]
      _ ≤ |f x| * |f y| * rdn_c14o_Kb M K e CD x y :=
          mul_le_mul_of_nonneg_left hG (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hK0 : ∀ x y, 0 ≤ rdn_c14o_Kb M K e CD x y := by
    intro x y; unfold rdn_c14o_Kb; split_ifs
    · exact hCD
    · exact rdn_c14o_Kern_nonneg hM K he x y
  have hsym : ∀ x y, rdn_c14o_Kb M K e CD x y = rdn_c14o_Kb M K e CD y x := by
    intro x y; unfold rdn_c14o_Kb
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), rdn_c14o_Kern_symm]
  have hrowK : ∀ x ∈ B, ∑ y ∈ B, rdn_c14o_Kb M K e CD x y ≤ CD + (4 * C₁ + 1) := by
    intro x hx
    rw [← add_sum_erase B _ hx]
    have hxx : rdn_c14o_Kb M K e CD x x = CD := by unfold rdn_c14o_Kb; rw [if_pos rfl]
    have hoff : ∑ y ∈ B.erase x, rdn_c14o_Kb M K e CD x y = ∑ y ∈ B.erase x, rdn_c14o_Kern M K e x y :=
      sum_congr rfl fun y hy => by
        unfold rdn_c14o_Kb; rw [if_neg (Ne.symm (ne_of_mem_erase hy))]
    rw [hxx, hoff]
    have := rdn_c14o_Kern_row hM hKε he hCn B hC₁ hrow x
    linarith
  rw [hexp]
  exact (sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y).trans
    (rdn_c14o_schur B f hf _ hK0 hsym (by positivity) hrowK)

end c14o

/-! ### The model experiment `rdM` -/

section inst

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rdn_c14o_apos {T : Finset V} {b : V → ℝ} (hbT : ∀ x ∈ T, 0 < b x) (v : V) :
    0 < rdA T b v := by
  unfold rdA; split_ifs with h
  · exact hbT v h
  · norm_num

theorem rdn_c14o_actK_avail (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (δ : ℝ) (j k : ℕ) {A : Finset V} {v : V}
    (hv : v ∈ (rdM G T b δ j).avail A) :
    (rdM G T b δ j).actK k v = b v * (1 - (rdM G T b δ j).ε) ^ k := by
  have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
  unfold SCClock.ClockData.actK
  rw [if_pos (show v ∈ (rdM G T b δ j).B from hvT)]
  change rdA T b v * _ = _
  unfold rdA; rw [if_pos hvT]

/-- Every posterior of the model experiment is an exterior model (activities `b(1−ε)^k`). -/
theorem rdn_c14o_isModel {d : ℕ} (P : DirectedProblem V d) {t : ℕ} (u : Word d t)
    {T : Finset V} {b : V → ℝ} (hmod : IsModel P (SCGreen.barePath P u) T b) {δ : ℝ}
    (hδ : 0 ≤ δ) (j k : ℕ) (A : Finset V) :
    IsModel P (SCGreen.barePath P u) ((rdM P.GS T b δ j).avail A)
      (fun v => b v * (1 - (rdM P.GS T b δ j).ε) ^ k) := by
  have hM := rdM_valid (G := P.GS) (T := T) (fun v => (hmod.2 v).1) hδ j
  have h1ε : 0 ≤ 1 - (rdM P.GS T b δ j).ε := by linarith [hM.eps_le_one]
  have hpow : (1 - (rdM P.GS T b δ j).ε) ^ k ≤ 1 :=
    pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  refine ⟨fun v hv => hmod.1 (SCClock.ClockData.mem_avail.mp hv).1, fun v => ⟨?_, ?_⟩⟩
  · exact mul_nonneg (hmod.2 v).1 (pow_nonneg h1ε k)
  · exact (mul_le_of_le_one_right (hmod.2 v).1 hpow).trans (hmod.2 v).2

/-- `hrow` at the model experiment, from `covsum_row` at radius `1` (at the model and at every
posterior model). -/
theorem rdn_c14o_hrow {d : ℕ} (P : DirectedProblem V d) {t : ℕ} (u : Word d t)
    {T : Finset V} {b : V → ℝ} (hmod : IsModel P (SCGreen.barePath P u) T b)
    (hbT : ∀ x ∈ T, 0 < b x) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) {C₁ : ℝ}
    (hcs : ∀ (T' : Finset V) (b' : V → ℝ), IsModel P (SCGreen.barePath P u) T' b' →
      ∀ x : V, ∑ y ∈ (ballX P (SCGreen.barePath P u) 1).erase x, |ncov P.GS b' T' x y| ≤ C₁) :
    ∀ A ∈ indepSets (rdM P.GS T b δ j).G (rdM P.GS T b δ j).S, ∀ (k : ℕ) (x : V),
      ∑ y ∈ (ballX P (SCGreen.barePath P u) 1).erase x,
        |SCClock.C9.Ymat (rdM P.GS T b δ j) A k x y| ≤ C₁ := by
  intro A hA k x
  have hM := rdM_valid (G := P.GS) (T := T) (fun v => (hmod.2 v).1) hδ j
  refine le_trans (sum_le_sum fun y hy => ?_)
    (hcs _ _ (rdn_c14o_isModel P u hmod hδ j k A) x)
  have hxy : x ≠ y := Ne.symm (ne_of_mem_erase hy)
  refine (rdn_c14o_abs_Ymat_le hM (rdn_c14o_apos hbT) hA k hxy).trans (le_of_eq ?_)
  exact congrArg abs (rd_ncov_congr (fun v hv => rdn_c14o_actK_avail P.GS T b δ j k hv) x y)

/-- `hdiag` at the model experiment, from the Euclidean row bound of `covpoint`. -/
theorem rdn_c14o_hdiag {d : ℕ} (P : DirectedProblem V d) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : ℕ) {C₂ : ℝ}
    (hcp : ∀ (b' : V → ℝ), (∀ v, 0 ≤ b' v ∧ b' v ≤ lamc d) → ∀ (T' : Finset V) (x : V),
      ∑ y ∈ univ.erase x, ncov P.GS b' T' x y ^ 2 ≤ C₂) :
    ∀ r, SCClock.annSet r ∈ indepSets (rdM P.GS T b δ j).G (rdM P.GS T b δ j).S → ∀ x,
      ∑ z, rdn_c14o_Ro (rdM P.GS T b δ j) r x z ^ 2 ≤
        max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) * C₂ := by
  intro r hA x
  have hM := rdM_valid (G := P.GS) (T := T) (fun v => (hb v).1) hδ j
  have h1ε : 0 ≤ 1 - (rdM P.GS T b δ j).ε := by linarith [hM.eps_le_one]
  have hpow : (1 - (rdM P.GS T b δ j).ε) ^ r.length ≤ 1 :=
    pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  have hbk : ∀ v, 0 ≤ b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length ∧
      b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length ≤ lamc d := fun v =>
    ⟨mul_nonneg (hb v).1 (pow_nonneg h1ε _), (mul_le_of_le_one_right (hb v).1 hpow).trans (hb v).2⟩
  have hlam : 0 ≤ max 1 (lamc d) := zero_le_one.trans (le_max_left _ _)
  have hL : 0 ≤ max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) := by
    positivity
  have hsum := hcp _ hbk ((rdM P.GS T b δ j).avail (SCClock.annSet r)) x
  have hdeg : ∀ v, (rdM P.GS T b δ j).G.degree v ≤ d + 1 := fun v => P.GS_degree_le v
  have hal : ∀ v, (rdM P.GS T b δ j).a v ≤ max 1 (lamc d) := fun v =>
    rd_amax (fun w => (hb w).2) v
  calc ∑ z, rdn_c14o_Ro (rdM P.GS T b δ j) r x z ^ 2
      ≤ ∑ z, max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) *
          ncov P.GS (fun v => b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length)
            ((rdM P.GS T b δ j).avail (SCClock.annSet r)) x z ^ 2 := by
        refine sum_le_sum fun z _ => ?_
        unfold rdn_c14o_Ro
        by_cases hxz : x = z
        · rw [if_pos hxz]
          have := sq_nonneg (ncov P.GS (fun v => b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length)
            ((rdM P.GS T b δ j).avail (SCClock.annSet r)) x z)
          rw [sq (0 : ℝ), mul_zero]
          exact mul_nonneg hL this
        · rw [if_neg hxz]
          have h := rdn_c14o_diag_le hM (rdn_c14o_apos hbT) hdeg hal r hA hxz
          rw [rd_ncov_congr (fun v hv => rdn_c14o_actK_avail P.GS T b δ j r.length hv) x z] at h
          exact h
    _ = max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) *
          ∑ z ∈ univ.erase x, ncov P.GS (fun v => b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length)
            ((rdM P.GS T b δ j).avail (SCClock.annSet r)) x z ^ 2 := by
        rw [← mul_sum, ← add_sum_erase univ _ (mem_univ x)]
        have h0 : ncov P.GS (fun v => b v * (1 - (rdM P.GS T b δ j).ε) ^ r.length)
            ((rdM P.GS T b δ j).avail (SCClock.annSet r)) x x = 0 := by
          unfold ncov; rw [if_neg (fun h => h.2.2 rfl)]
        rw [h0]; ring
    _ ≤ max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) * C₂ :=
        mul_le_mul_of_nonneg_left hsum hL

end inst

/-! ### The node -/

/-- **[C14-O] from `covpoint` and `covsum_row`** (the sharper form; `δ₀ = 1`,
`C = λKC₂ + 4C₁ + 1`). -/
theorem rdn_c14o_of {d : ℕ} (H_covpoint : CovPointStmt d) (H_covsum_row : CovSumRowStmt d) :
    RdC14oNode d := by
  obtain ⟨β, C₂, -, -, hC₂, hcp⟩ := H_covpoint
  obtain ⟨C₁, hC₁, hcs⟩ := H_covsum_row 1
  have hlam : 0 ≤ max 1 (lamc d) := zero_le_one.trans (le_max_left _ _)
  have hCD : 0 ≤ max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) * C₂ := by
    positivity
  refine ⟨1, one_pos, le_rfl, fun δ hδ0 hδ1 =>
    ⟨max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)) * C₂ + (4 * C₁ + 1),
      by positivity, ?_⟩⟩
  intro V _ _ P t u hlive T b hmod hbT
  obtain ⟨amin, hamin, ha⟩ := rd_amin (T := T) hbT
  have hCn0 : 0 ≤ rdCn (Fintype.card V : ℝ) amin 0 := by unfold rdCn; positivity
  refine ⟨⌈2 * (T.card : ℝ) + rdCn (Fintype.card V : ℝ) amin 0 * (Fintype.card V : ℝ)⌉₊,
    fun j hj f hf => ?_⟩
  have hM := rdM_valid (G := P.GS) (T := T) (fun v => (hmod.2 v).1) hδ0.le j
  have hKε : (((j + 1 : ℕ) : ℝ)) * (rdM P.GS T b δ j).ε ≤ 1 := (rdM_Keps hδ0.le j).trans hδ1
  have hε0 : 0 ≤ (rdM P.GS T b δ j).ε := hM.eps_nonneg
  have hjR : 2 * (T.card : ℝ) + rdCn (Fintype.card V : ℝ) amin 0 * (Fintype.card V : ℝ) ≤
      (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hεn : 2 * ((rdM P.GS T b δ j).S.card : ℝ) * (rdM P.GS T b δ j).ε ≤ 1 := by
    change 2 * (T.card : ℝ) * (rdM P.GS T b δ j).ε ≤ 1
    have h2 : 2 * (T.card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [hj1]; nlinarith [mul_nonneg hCn0 hcard]
    exact (mul_le_mul_of_nonneg_right h2 hε0).trans hKε
  have hCnε : rdCn (Fintype.card V : ℝ) amin 0 * (rdM P.GS T b δ j).ε * (Fintype.card V : ℝ) ≤ 1 := by
    have h2 : rdCn (Fintype.card V : ℝ) amin 0 * (Fintype.card V : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [hj1]; nlinarith
    calc rdCn (Fintype.card V : ℝ) amin 0 * (rdM P.GS T b δ j).ε * (Fintype.card V : ℝ)
        = (rdCn (Fintype.card V : ℝ) amin 0 * (Fintype.card V : ℝ)) * (rdM P.GS T b δ j).ε := by
          ring
      _ ≤ ((j + 1 : ℕ) : ℝ) * (rdM P.GS T b δ j).ε := mul_le_mul_of_nonneg_right h2 hε0
      _ ≤ 1 := hKε
  have hrow := rdn_c14o_hrow P u hmod hbT hδ0.le j (hcs V P t u hlive)
  have hdiag := rdn_c14o_hdiag P (fun v => hmod.2 v) hbT hδ0.le j
    (fun b' hb' T' x => (hcp V P.GS (fun v => P.GS_degree_le v) b' hb' T').2 x)
  exact rdn_c14o_core hM (rdn_c14o_apos hbT) hεn hamin ha hKε hCnε
    (ballX P (SCGreen.barePath P u) 1) hC₁ hCD hrow hdiag f hf

/-- **[C14-O]** (clocks.md §5: "Remove the diagonal of `R_t`, obtaining `R_t^o`. On `𝓑` the
off-diagonal part of `∫_0^δ E R_tR_tᵀ dt = Y_0 − E Y_δ` has bounded operator norm by §2 … Thus
(C14) holds with `R_t^o`"). Task name; signature = `PlanSigs2.lean:30`. -/
theorem rdn_c14o_proof {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_covsum_row : CovSumRowStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d) : RdC14oNode d :=
  rdn_c14o_of H_covpoint H_covsum_row

theorem rdn_c14o {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_covsum_row : CovSumRowStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d) : RdC14oNode d := by
  exact rdn_c14o_proof hd H_covpoint H_covsum_row H_mrow_allLen H_intW_sq_le

end NP
end SCClkRows
end CritFPTAS
