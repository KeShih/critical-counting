import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `c12_act` ([C12-ACT]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 426 (`CritFPTAS.SCClkRows.N.c12_act`), signature
copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report
§11.2). No `may_assume` hypotheses. `c12_act_proof` is the theorem under the prover-task name,
`c12_act` the same theorem under its plan name, `c12_act_asStmt : C12ActStmt d` the consumer form
(used by `row_disc`).

Source (clocks.md (C12): "Write `B̃_t` for its absolute majorant … Then `(B̃_t f)² ≤ T(f²)` … Take
`T` to be `e^δ` times the ordered exponential series of the `Q_t` up to `δ`, by Cauchy–Schwarz over
the time integrals and series"), on the grid of the discrete clocks.

## Proof

Write `ε = ε_j`, `B_m = ∏_{k<m} (I + ε Ã_k)` and `P_m = ∏_{k<m} (I + ε Q_k)`, `Q_k = Q_{t_{k+1}}`
(products in increasing order, so `B_{m+1} = B_m (I + ε Ã_m)`).

* **Step inequality** (`c12_act_step`): `(a + εb)² ≤ (1+ε)(a² + εb²)` (the difference is
  `ε(a−b)²`), so with `b = (Ã_m g)(y)` and the hypothesis `(Ã_m g)² ≤ Q_m(g²)`:
  `((I+εÃ_m)g)(y)² ≤ (1+ε)((I+εQ_m)(g²))(y)`.
* **Induction** (`c12_act_gen`): for every `m ≤ j` and every `g`,
  `(B_m g)(x)² ≤ (1+ε)^m (P_m(g²))(x)`: apply the induction hypothesis at `g' = (I+εÃ_m)g`, then the
  step inequality inside the nonnegative matrix `P_m` (`c12_act_mulVec_mono`). Nonnegativity of the
  `Ã_k` is not needed.
* **Constants**: `(1+ε)^m ≤ e^{εm} ≤ e^{εj} ≤ e^δ` (`Real.add_one_le_exp`, `ε_j ≤ δ/j` from
  `SCClock.gridT_hit`).
* **Partial ≤ full product** (`c12_act_partial_le`): for `h ≥ 0`, `P_m h ≤ P_{m+1} h = P_m h +
  ε P_m Q_m h` entrywise (`Q_k ≥ 0` needs `C_q ≥ 0`: `c12_act_Qu_nonneg`), so `P_m h ≤ P_j h`.
* `𝖳_j = e^δ P_j` (`c12_act_Tj_eq`). Note for consumers: in `SCClkRowsDefs.Tj` the factor binder
  `k` is elaborated at type `ℝ`, so the index list is `List.range j` coerced to `List ℝ` through the
  list monad; `c12_act_Tj_eq` rewrites it to the product indexed by `k : ℕ`.

Reuse: none of the helper facts exists in the root, CriticalCounting or Mathlib in this form (Mathlib
has only `Matrix.pow_apply_nonneg` for powers of one nonnegative matrix); used `SCClock.gridT_hit`,
`Walks.greenLen`, and Mathlib `Matrix.mulVec_mulVec`, `Matrix.add_mulVec`, `Matrix.one_mulVec`,
`Matrix.smul_mulVec`, `Matrix.mulVec_smul`, `Matrix.mul_apply`, `Matrix.one_apply`,
`List.range_succ`, `List.prod_append`, `List.bind_eq_flatMap`, `List.pure_def`,
`List.flatMap_cons`, `Real.add_one_le_exp`, `Real.exp_nat_mul`, `Real.rpow_nonneg`,
`pow_le_pow_left₀`, `Nat.le_induction`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph Matrix

section c12act

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered product over `range (m+1)` splits off its last factor on the right. -/
theorem c12_act_prod_succ (F : ℕ → Matrix V V ℝ) (m : ℕ) :
    ((List.range (m + 1)).map F).prod = ((List.range m).map F).prod * F m := by
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- Products of entrywise nonnegative matrices are entrywise nonnegative. -/
theorem c12_act_prod_nonneg (F : ℕ → Matrix V V ℝ) (hF : ∀ k x y, 0 ≤ F k x y) (m : ℕ) :
    ∀ x y, 0 ≤ ((List.range m).map F).prod x y := by
  induction m with
  | zero =>
    intro x y
    simp only [List.range_zero, List.map_nil, List.prod_nil]
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro x y
    rw [c12_act_prod_succ, Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (ih x z) (hF m z y)

/-- `I + ε A ≥ 0` entrywise for `ε ≥ 0`, `A ≥ 0`. -/
theorem c12_act_one_add_nonneg {ε : ℝ} (hε : 0 ≤ ε) (A : Matrix V V ℝ) (hA : ∀ x y, 0 ≤ A x y) :
    ∀ x y, 0 ≤ ((1 : Matrix V V ℝ) + ε • A) x y := by
  intro x y
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have := mul_nonneg hε (hA x y)
  split_ifs <;> linarith

/-- A nonnegative matrix is monotone. -/
theorem c12_act_mulVec_mono (M : Matrix V V ℝ) (hM : ∀ x y, 0 ≤ M x y) {g h : V → ℝ}
    (hgh : ∀ y, g y ≤ h y) (x : V) : (M *ᵥ g) x ≤ (M *ᵥ h) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hgh y) (hM x y)

/-- A nonnegative matrix maps nonnegative vectors to nonnegative vectors. -/
theorem c12_act_mulVec_nonneg (M : Matrix V V ℝ) (hM : ∀ x y, 0 ≤ M x y) {h : V → ℝ}
    (hh : ∀ y, 0 ≤ h y) (x : V) : 0 ≤ (M *ᵥ h) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_nonneg fun y _ => mul_nonneg (hM x y) (hh y)

theorem c12_act_one_add_mulVec (ε : ℝ) (A : Matrix V V ℝ) (g : V → ℝ) (y : V) :
    (((1 : Matrix V V ℝ) + ε • A) *ᵥ g) y = g y + ε * (A *ᵥ g) y := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rfl

/-- **Step inequality**: `((I+εÃ)g)² ≤ (1+ε)(I+εQ)(g²)` pointwise, from `(Ãg)² ≤ Q(g²)`. -/
theorem c12_act_step {ε : ℝ} (hε : 0 ≤ ε) (A Q : Matrix V V ℝ) (g : V → ℝ) (y : V)
    (hAQ : (A *ᵥ g) y ^ 2 ≤ (Q *ᵥ fun z => g z ^ 2) y) :
    (((1 : Matrix V V ℝ) + ε • A) *ᵥ g) y ^ 2 ≤
      (1 + ε) * (((1 : Matrix V V ℝ) + ε • Q) *ᵥ fun z => g z ^ 2) y := by
  rw [c12_act_one_add_mulVec, c12_act_one_add_mulVec]
  set a := g y
  set b := (A *ᵥ g) y
  set q := (Q *ᵥ fun z => g z ^ 2) y
  have h1 : 0 ≤ ε * (a - b) ^ 2 := mul_nonneg hε (sq_nonneg _)
  have h2 : 0 ≤ (1 + ε) * ε * (q - b ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) hε) (by linarith)
  nlinarith [h1, h2]

/-- **Generic ordered-product Cauchy–Schwarz**: if `(Ã_k g)² ≤ Q_k(g²)` for `k < j` and `Q_k ≥ 0`,
then `(B_m g)² ≤ (1+ε)^m P_m(g²)` for `m ≤ j`, `B_m = ∏_{k<m}(I+εÃ_k)`, `P_m = ∏_{k<m}(I+εQ_k)`. -/
theorem c12_act_gen (A Q : ℕ → Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ0 : ∀ k x y, 0 ≤ Q k x y) (j : ℕ)
    (hA : ∀ k, k < j → ∀ (g : V → ℝ) (y : V), (A k *ᵥ g) y ^ 2 ≤ (Q k *ᵥ fun z => g z ^ 2) y) :
    ∀ m, m ≤ j → ∀ (g : V → ℝ) (x : V),
      ((((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • A k).prod) *ᵥ g) x ^ 2 ≤
        (1 + ε) ^ m *
          ((((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod) *ᵥ
            fun z => g z ^ 2) x := by
  intro m
  induction m with
  | zero =>
    intro _ g x
    simp
  | succ m ih =>
    intro hm g x
    have hPQ0 := c12_act_prod_nonneg (fun k => (1 : Matrix V V ℝ) + ε • Q k)
      (fun k => c12_act_one_add_nonneg hε (Q k) (hQ0 k)) m
    rw [c12_act_prod_succ, c12_act_prod_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set g' := ((1 : Matrix V V ℝ) + ε • A m) *ᵥ g with hg'
    have h1 := ih (by omega) g' x
    have h2 : ∀ y, g' y ^ 2 ≤
        (1 + ε) * (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2) y :=
      fun y => c12_act_step hε (A m) (Q m) g y (hA m (by omega) g y)
    have h3 := c12_act_mulVec_mono _ hPQ0 h2 x
    have h4 : (((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod *ᵥ
        fun y => (1 + ε) * (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2) y) x =
        (1 + ε) * (((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod *ᵥ
          (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2)) x := by
      have : (fun y => (1 + ε) * (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2) y) =
          (1 + ε) • (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2) := rfl
      rw [this, Matrix.mulVec_smul]
      rfl
    rw [h4] at h3
    calc _ ≤ _ := h1
      _ ≤ (1 + ε) ^ m * ((1 + ε) * (((List.range m).map fun k =>
            (1 : Matrix V V ℝ) + ε • Q k).prod *ᵥ
              (((1 : Matrix V V ℝ) + ε • Q m) *ᵥ fun z => g z ^ 2)) x) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) _)
      _ = _ := by ring

/-- **Partial ≤ full product**: for `h ≥ 0` and `m ≤ j`, `P_m h ≤ P_j h` entrywise. -/
theorem c12_act_partial_le (Q : ℕ → Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ0 : ∀ k x y, 0 ≤ Q k x y) {h : V → ℝ} (hh : ∀ y, 0 ≤ h y) (x : V) {m j : ℕ}
    (hm : m ≤ j) :
    ((((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod) *ᵥ h) x ≤
      ((((List.range j).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod) *ᵥ h) x := by
  induction j, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    have hPQ0 := c12_act_prod_nonneg (fun k => (1 : Matrix V V ℝ) + ε • Q k)
      (fun k => c12_act_one_add_nonneg hε (Q k) (hQ0 k)) n
    rw [c12_act_prod_succ, ← Matrix.mulVec_mulVec]
    refine c12_act_mulVec_mono _ hPQ0 (fun y => ?_) x
    rw [c12_act_one_add_mulVec]
    have := mul_nonneg hε (c12_act_mulVec_nonneg (Q n) (hQ0 n) hh y)
    linarith

end c12act

/-- `G_m(x,y) ≥ 0`. -/
theorem c12_act_greenLen_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d l : ℕ) (x y : V) : 0 ≤ Walks.greenLen G d l x y := by
  unfold Walks.greenLen
  exact sum_nonneg fun p _ => by positivity

/-- `Q_u ≥ 0` entrywise for `C_q ≥ 0`, `u ≥ 0`. -/
theorem c12_act_Qu_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {α Cq u : ℝ} (hCq : 0 ≤ Cq) (hu : 0 ≤ u) (x y : V) :
    0 ≤ Qu G d α Cq u x y := by
  unfold Qu
  exact mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg hu _))
    (sum_nonneg fun m _ => c12_act_greenLen_nonneg G d m x y)

theorem c12_act_map_flatMap_cast {M : Type*} (l : List ℕ) (F : ℝ → M) :
    List.map F (List.flatMap (fun a : ℕ => [(a : ℝ)]) l) = l.map fun a : ℕ => F (a : ℝ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **Bridge for `Tj`.** In `SCClkRowsDefs.Tj` the binder `k` of the factor is elaborated at type
`ℝ` (from the ascription `(k : ℝ)`), so the index list is `List.range j` coerced to `List ℝ` through
the list monad (`List.range j >>= fun a => pure ↑a`). This is the same ordered product as the one
indexed by `k : ℕ`: `𝖳_j = e^δ ∏_{k<j} (I + ε_j Q_{(k+1)δ/j})`. -/
theorem c12_act_Tj_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (α δ Cq : ℝ) (j : ℕ) :
    Tj G d α δ Cq j = Real.exp δ • ((List.range j).map fun k : ℕ =>
      (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j)).prod := by
  unfold Tj
  congr 2
  simp only [List.bind_eq_flatMap, List.pure_def]
  exact c12_act_map_flatMap_cast _ _

/-- **[C12-ACT]** under the prover-task name; the type is the frozen statement verbatim. -/
theorem c12_act_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {α δ Cq : ℝ} (hCq : 0 ≤ Cq) (hδ0 : 0 < δ) {j : ℕ} (hj : 0 < j)
    (At : ℕ → Matrix V V ℝ) (hA0 : ∀ k x y, 0 ≤ At k x y)
    (hA : ∀ k, k < j → ∀ (g : V → ℝ) (x : V),
      (∑ y, At k x y * g y) ^ 2 ≤ ∑ y, Qu G d α Cq (((k : ℝ) + 1) * δ / j) x y * g y ^ 2)
    (m : ℕ) (hm : m ≤ j) (f : V → ℝ) (x : V) :
    (∑ y, ((List.range m).map (fun k => (1 : Matrix V V ℝ) + epsJ δ j • At k)).prod x y * f y) ^ 2
      ≤ ∑ y, Tj G d α δ Cq j x y * f y ^ 2 := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hε := SCClock.gridT_hit (τ := δ) hδ0.le hj
  have hε0 : 0 ≤ epsJ δ j := by unfold epsJ; exact hε.2.1
  have hεle : epsJ δ j ≤ δ / j := by unfold epsJ; exact hε.2.2.1
  set ε := epsJ δ j with hεdef
  set Q : ℕ → Matrix V V ℝ := fun k => Qu G d α Cq (((k : ℝ) + 1) * δ / j) with hQdef
  have hQ0 : ∀ k x y, 0 ≤ Q k x y := fun k x y =>
    c12_act_Qu_nonneg G d hCq (by positivity) x y
  have hPQ0 := c12_act_prod_nonneg (fun k => (1 : Matrix V V ℝ) + ε • Q k)
    (fun k => c12_act_one_add_nonneg hε0 (Q k) (hQ0 k)) m
  have hf2 : ∀ y, 0 ≤ f y ^ 2 := fun y => sq_nonneg _
  -- the induction
  have key := c12_act_gen At Q hε0 hQ0 j (fun k hk g y => hA k hk g y) m hm f x
  -- constants
  have hpow : (1 + ε) ^ m ≤ Real.exp δ := by
    have h1 : (1 + ε) ^ m ≤ Real.exp ε ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) m
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hmR : (m : ℝ) ≤ j := by exact_mod_cast hm
    calc (m : ℝ) * ε ≤ j * ε := mul_le_mul_of_nonneg_right hmR hε0
      _ ≤ j * (δ / j) := mul_le_mul_of_nonneg_left hεle hjR.le
      _ = δ := by field_simp
  have hnn := c12_act_mulVec_nonneg _ hPQ0 hf2 x
  have hmono := c12_act_partial_le Q hε0 hQ0 hf2 x hm
  -- `𝖳_j = e^δ P_j`
  have hT : ∑ y, Tj G d α δ Cq j x y * f y ^ 2 =
      Real.exp δ * ((((List.range j).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod) *ᵥ
        fun z => f z ^ 2) x := by
    rw [c12_act_Tj_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum]
    rfl
  rw [hT]
  calc (∑ y, ((List.range m).map (fun k => (1 : Matrix V V ℝ) + ε • At k)).prod x y * f y) ^ 2
      = ((((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • At k).prod) *ᵥ f) x ^ 2 := rfl
    _ ≤ _ := key
    _ ≤ Real.exp δ * ((((List.range m).map fun k => (1 : Matrix V V ℝ) + ε • Q k).prod) *ᵥ
        fun z => f z ^ 2) x := mul_le_mul_of_nonneg_right hpow hnn
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (Real.exp_pos δ).le

/-- **[C12-ACT]** under its plan name (node-file convention, report §11.2). -/
theorem c12_act {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {α δ Cq : ℝ} (hCq : 0 ≤ Cq) (hδ0 : 0 < δ) {j : ℕ} (hj : 0 < j)
    (At : ℕ → Matrix V V ℝ) (hA0 : ∀ k x y, 0 ≤ At k x y)
    (hA : ∀ k, k < j → ∀ (g : V → ℝ) (x : V),
      (∑ y, At k x y * g y) ^ 2 ≤ ∑ y, Qu G d α Cq (((k : ℝ) + 1) * δ / j) x y * g y ^ 2)
    (m : ℕ) (hm : m ≤ j) (f : V → ℝ) (x : V) :
    (∑ y, ((List.range m).map (fun k => (1 : Matrix V V ℝ) + epsJ δ j • At k)).prod x y * f y) ^ 2
      ≤ ∑ y, Tj G d α δ Cq j x y * f y ^ 2 :=
  c12_act_proof G hCq hδ0 hj At hA0 hA m hm f x

/-- The consumer form `C12ActStmt d` (the `may_assume` type used by `row_disc`). -/
theorem c12_act_asStmt (d : ℕ) : C12ActStmt d := by
  intro V _ _ G _ α δ Cq hCq hδ0 j hj At hA0 hA m hm f x
  exact c12_act_proof G hCq hδ0 hj At hA0 hA m hm f x

end NP
end SCClkRows
end CritFPTAS
