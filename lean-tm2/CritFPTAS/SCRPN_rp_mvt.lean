import CritFPTAS.SCRP

/-!
# RP node `rp_mvt` — proof (node file)

Obligation `scheat`, node **RP-MVT** (`reports/SCHEAT-design.md` §3.4, §11.3). This file proves the
frozen statement `CritFPTAS.SCRP.rp_mvt` of `SCRPNodes.lean:49` (frozen, sha256
`dab574365b4566d932e31546b91516eca549c083de85ad0aebc98963a54cd754` of `SCRPNodes.lean`), restated
verbatim below as `CritFPTAS.SCRP.N.rp_mvt` (node-file convention, §11.2) and as
`CritFPTAS.SCRP.rp_mvt_proof`. It has no `may_assume` entries, so there are **no hypotheses beyond
the frozen statement's own**. It does not import `SCRPNodes`.

## Proof
* **Evaluator.** `rp_mvt_ev act y y' S u k γ` is the value at `γ` of the tree whose `S`-values are
  `y_σ + u (y'_σ − y_σ)`, computed by `k` further levels of the angle recursion `angA (act γ)` below
  `γ`, with the leaf values `y` after `k` levels (pattern: `critSSMGen_tc_full_ev` of
  `snangN_critSSMGen_tc_full`). The interpolating tree is `γ ↦ ev u (R − |γ|) γ`.
* **Endpoints** (`rp_mvt_ev_endpoint`, uniqueness of the recursion solution off `S`, induction on
  `R − |γ|`): at `u = 0` the evaluator is `y`, at `u = 1` it is `y'` (using `hleaf`).
* **Derivative** (`rp_mvt_ev_hasDerivAt`): `u ↦ ev u k γ` has derivative `rp_mvt_dev u k γ`, which
  is `y'_σ − y_σ` on `S` and `Σᵢ (−tanh(angA) · tanh(child)) · dev(child)` off `S`, by the chain rule
  for the angle map along curves, `rp_mvt_hasDerivAt_angA`
  (`∂angA/∂yᵢ = −tanh(angA λ y) · tanh yᵢ` for every `λ`).
* **Route expansion** (`rp_mvt_dev_bound`, induction on `R − |γ|`):
  `pathW w γ · |dev u (R−|γ|) γ| ≤ Σ_{σ∈S, γ ≤ σ} pathW w σ · |y_σ − y'_σ|` with
  `w = angDer (ev u (R − |·|) ·)`; the children's sums are combined by `rp_mvt_sum_children` (each
  `σ` extends at most one child of `γ`).
* **Mean value theorem** (`exists_hasDerivAt_eq_slope` on `[0,1]`): the point `c ∈ (0,1)` gives
  `ys := ev c (R − |·|) ·`: it follows the recursion off `S` (`rp_mvt_ys_rec`), has the leaf values
  of `y` (`rp_mvt_ys_leaf`), and its `S`-values `y_σ + c (y'_σ − y_σ)` lie in `uIcc (y σ) (y' σ)`
  (`rp_mvt_ys_mem`).

The proof uses neither `hS` (prefix-freeness) nor `hSR` (depth bound): a node of `S` is never looked
below, and a node of `S` deeper than `R` is never reached (its term on the right is nonnegative).

## Reused
* `CritFPTAS.SCRP.angA`, `CritFPTAS.SCRP.angDer`, `CritFPTAS.SCRP.angDer_nonneg` (`SCRP`);
  `CritFPTAS.SCAng.pathW`, `pathW_nil`, `pathW_nonneg`, `pathW_append_single` (`SCAngTree`).
* Adapted (re-run, generalized from `Fin k`/lines to any finite alphabet and any differentiable
  curve): `CriticalCounting.prod_sech_eq_exp` → `rp_mvt_prod_sech_eq_exp`,
  `CriticalCounting.hasDerivAt_angF_line` → `rp_mvt_hasDerivAt_prod_sech`, `rp_mvt_hasDerivAt_angA`
  (`HardCore/Contraction.lean:132–165`); the evaluator pattern of `snangN_critSSMGen_tc_full`.
* Mathlib: `exists_hasDerivAt_eq_slope`, `HasDerivAt.arsinh`, `HasDerivAt.cosh`, `HasDerivAt.log`,
  `HasDerivAt.exp`, `HasDerivAt.fun_sum`, `HasDerivAt.const_mul`, `HasDerivAt.congr_deriv`,
  `hasDerivAt_mul_const`, `hasDerivAt_const`, `Real.sinh_arsinh`, `Real.cosh_arsinh`,
  `Real.tanh_eq_sinh_div_cosh`, `Real.exp_sum`, `Real.exp_log`, `Finset.abs_sum_le_sum_abs`,
  `Finset.sum_filter`, `Finset.sum_comm`, `Finset.sum_eq_single`, `Finset.single_le_sum`,
  `Finset.filter_true_of_mem`, `List.prefix_concat_iff`, `List.prefix_of_prefix_length_le`,
  `List.IsPrefix.eq_of_length`, `List.prefix_nil`, `Set.mem_uIcc`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCRP.N

open CritFPTAS.SCAng CritFPTAS.SCRP

/-! ### The chain rule for the angle map on a general alphabet -/

section Deriv

variable {ι : Type*} [Fintype ι]

/-- `∏ sech = exp(−Σ log cosh)` over any finite index type (`CriticalCounting.prod_sech_eq_exp`
on a general alphabet). -/
lemma rp_mvt_prod_sech_eq_exp (y : ι → ℝ) :
    ∏ i, (Real.cosh (y i))⁻¹ = Real.exp (-∑ i, Real.log (Real.cosh (y i))) := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_log (Real.cosh_pos _)]

/-- Derivative of `v ↦ ∏ᵢ sech (fᵢ v)` along differentiable curves (the first half of
`CriticalCounting.hasDerivAt_angF_line`, for curves and a general alphabet). -/
lemma rp_mvt_hasDerivAt_prod_sech {f : ι → ℝ → ℝ} {f' : ι → ℝ} {u : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) u) :
    HasDerivAt (fun v => ∏ i, (Real.cosh (f i v))⁻¹)
      ((∏ i, (Real.cosh (f i u))⁻¹) * -∑ i, Real.tanh (f i u) * f' i) u := by
  have hlog : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun v => Real.log (Real.cosh (f i v)))
      (Real.sinh (f i u) * f' i / Real.cosh (f i u)) u := fun i _ =>
    ((hf i).cosh).log (Real.cosh_pos _).ne'
  have hexp := (HasDerivAt.fun_sum hlog).neg.exp
  have e1 : (fun v => ∏ i, (Real.cosh (f i v))⁻¹) =
      fun v => Real.exp (-∑ i, Real.log (Real.cosh (f i v))) :=
    funext fun v => rp_mvt_prod_sech_eq_exp (fun i => f i v)
  rw [e1]
  have hexp' : HasDerivAt (fun v => Real.exp (-∑ i, Real.log (Real.cosh (f i v))))
      (Real.exp (-∑ i, Real.log (Real.cosh (f i u))) *
        -∑ i, Real.sinh (f i u) * f' i / Real.cosh (f i u)) u := hexp
  refine hexp'.congr_deriv ?_
  rw [← rp_mvt_prod_sech_eq_exp (fun i => f i u)]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.tanh_eq_sinh_div_cosh]; ring

/-- **Chain rule for the angle map** along differentiable curves, on any finite alphabet and for
every `λ` (`CriticalCounting.hasDerivAt_angF_line`, generalized):
`∂angA/∂yᵢ = −tanh(angA λ y) · tanh yᵢ`. -/
theorem rp_mvt_hasDerivAt_angA (lam : ℝ) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {u : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) u) :
    HasDerivAt (fun v => angA lam (fun i => f i v))
      (∑ i, -(Real.tanh (angA lam (fun i => f i u)) * Real.tanh (f i u)) * f' i) u := by
  have h : HasDerivAt (fun v => angA lam (fun i => f i v))
      ((Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (f i u))⁻¹) ^ 2))⁻¹ *
        (Real.sqrt lam * ((∏ i, (Real.cosh (f i u))⁻¹) * -∑ i, Real.tanh (f i u) * f' i))) u :=
    ((rp_mvt_hasDerivAt_prod_sech hf).const_mul (Real.sqrt lam)).arsinh
  refine h.congr_deriv ?_
  have hT : Real.tanh (angA lam (fun i => f i u)) =
      (Real.sqrt lam * ∏ i, (Real.cosh (f i u))⁻¹) /
        Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (f i u))⁻¹) ^ 2) := by
    unfold angA
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]
  rw [hT]
  have hs : ∀ T : ℝ, ∑ i, -(T * Real.tanh (f i u)) * f' i = -T * ∑ i, Real.tanh (f i u) * f' i :=
    fun T => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, div_eq_mul_inv]
  ring

end Deriv

/-! ### The interpolating evaluator -/

section Eval

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **interpolating evaluator** (helper of node `rp_mvt`): at a node of `S` the interpolated
value `y_σ + u (y'_σ − y_σ)`; otherwise `y γ` after `0` further levels, and the angle recursion
`angA (act γ)` of the children evaluated with `k` further levels after `k + 1` levels. -/
def rp_mvt_ev (act : List α → ℝ) (y y' : List α → ℝ) (S : Finset (List α)) (u : ℝ) :
    ℕ → List α → ℝ
  | 0, γ => if γ ∈ S then y γ + u * (y' γ - y γ) else y γ
  | k + 1, γ => if γ ∈ S then y γ + u * (y' γ - y γ) else
      angA (act γ) (fun i => rp_mvt_ev act y y' S u k (γ ++ [i]))

/-- The derivative of the evaluator in `u` (helper of node `rp_mvt`). -/
def rp_mvt_dev (act : List α → ℝ) (y y' : List α → ℝ) (S : Finset (List α)) (u : ℝ) :
    ℕ → List α → ℝ
  | 0, γ => if γ ∈ S then y' γ - y γ else 0
  | k + 1, γ => if γ ∈ S then y' γ - y γ else
      ∑ i, -(Real.tanh (angA (act γ) (fun j => rp_mvt_ev act y y' S u k (γ ++ [j]))) *
        Real.tanh (rp_mvt_ev act y y' S u k (γ ++ [i]))) * rp_mvt_dev act y y' S u k (γ ++ [i])

variable {act : List α → ℝ} {y y' : List α → ℝ} {S : Finset (List α)}

lemma rp_mvt_ev_mem {γ : List α} (hγ : γ ∈ S) (u : ℝ) (k : ℕ) :
    rp_mvt_ev act y y' S u k γ = y γ + u * (y' γ - y γ) := by
  cases k <;> simp only [rp_mvt_ev, if_pos hγ]

lemma rp_mvt_ev_zero {γ : List α} (hγ : γ ∉ S) (u : ℝ) :
    rp_mvt_ev act y y' S u 0 γ = y γ := by
  simp only [rp_mvt_ev, if_neg hγ]

lemma rp_mvt_ev_succ {γ : List α} (hγ : γ ∉ S) (u : ℝ) (k : ℕ) :
    rp_mvt_ev act y y' S u (k + 1) γ = angA (act γ) (fun i => rp_mvt_ev act y y' S u k (γ ++ [i])) := by
  simp only [rp_mvt_ev, if_neg hγ]

lemma rp_mvt_dev_mem {γ : List α} (hγ : γ ∈ S) (u : ℝ) (k : ℕ) :
    rp_mvt_dev act y y' S u k γ = y' γ - y γ := by
  cases k <;> simp only [rp_mvt_dev, if_pos hγ]

lemma rp_mvt_dev_zero {γ : List α} (hγ : γ ∉ S) (u : ℝ) :
    rp_mvt_dev act y y' S u 0 γ = 0 := by
  simp only [rp_mvt_dev, if_neg hγ]

lemma rp_mvt_dev_succ {γ : List α} (hγ : γ ∉ S) (u : ℝ) (k : ℕ) :
    rp_mvt_dev act y y' S u (k + 1) γ =
      ∑ i, -(Real.tanh (angA (act γ) (fun j => rp_mvt_ev act y y' S u k (γ ++ [j]))) *
        Real.tanh (rp_mvt_ev act y y' S u k (γ ++ [i]))) * rp_mvt_dev act y y' S u k (γ ++ [i]) := by
  simp only [rp_mvt_dev, if_neg hγ]

/-- **Uniqueness of the recursion solution off `S`**: a tree `z` that follows the angle recursion
at the unstopped nodes of depth `< R`, equals `y` at the unstopped depth-`R` nodes, and has the
interpolated values on `S`, is the evaluator. -/
lemma rp_mvt_ev_endpoint (R : ℕ) (z : List α → ℝ) (u : ℝ)
    (hzS : ∀ σ ∈ S, y σ + u * (y' σ - y σ) = z σ)
    (hrec : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      z γ = angA (act γ) (fun i => z (γ ++ [i])))
    (hlf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = z γ) :
    ∀ (k : ℕ) (γ : List α), γ.length + k = R → (∀ σ ∈ S, σ <+: γ → σ = γ) →
      rp_mvt_ev act y y' S u k γ = z γ := by
  intro k
  induction k with
  | zero =>
    intro γ hlen hpre
    by_cases hγ : γ ∈ S
    · rw [rp_mvt_ev_mem hγ]; exact hzS γ hγ
    · rw [rp_mvt_ev_zero hγ]
      exact hlf γ (by omega) fun σ hσ hp => hγ (hpre σ hσ hp ▸ hσ)
  | succ k ih =>
    intro γ hlen hpre
    by_cases hγ : γ ∈ S
    · rw [rp_mvt_ev_mem hγ]; exact hzS γ hγ
    · have hns : ∀ σ ∈ S, ¬ σ <+: γ := fun σ hσ hp => hγ (hpre σ hσ hp ▸ hσ)
      rw [rp_mvt_ev_succ hγ, hrec γ (by omega) hns]
      congr 1
      funext i
      refine ih (γ ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
        fun σ hσ hp => ?_
      rcases List.prefix_concat_iff.1 hp with h | h
      · exact h
      · exact absurd h (hns σ hσ)

/-- **Derivative of the evaluator**: `u ↦ ev u k γ` has derivative `dev u k γ`. -/
lemma rp_mvt_ev_hasDerivAt (u : ℝ) : ∀ (k : ℕ) (γ : List α),
    HasDerivAt (fun v => rp_mvt_ev act y y' S v k γ) (rp_mvt_dev act y y' S u k γ) u := by
  have hS : ∀ (k : ℕ) (γ : List α), γ ∈ S →
      HasDerivAt (fun v => rp_mvt_ev act y y' S v k γ) (rp_mvt_dev act y y' S u k γ) u := by
    intro k γ hγ
    have e : (fun v => rp_mvt_ev act y y' S v k γ) = fun v => y γ + v * (y' γ - y γ) :=
      funext fun v => rp_mvt_ev_mem hγ v k
    rw [e, rp_mvt_dev_mem hγ]
    exact (hasDerivAt_mul_const (y' γ - y γ)).const_add (y γ)
  intro k
  induction k with
  | zero =>
    intro γ
    by_cases hγ : γ ∈ S
    · exact hS 0 γ hγ
    · have e : (fun v => rp_mvt_ev act y y' S v 0 γ) = fun _ => y γ :=
        funext fun v => rp_mvt_ev_zero hγ v
      rw [e, rp_mvt_dev_zero hγ]
      exact hasDerivAt_const u (y γ)
  | succ k ih =>
    intro γ
    by_cases hγ : γ ∈ S
    · exact hS (k + 1) γ hγ
    · have e : (fun v => rp_mvt_ev act y y' S v (k + 1) γ) =
          fun v => angA (act γ) (fun i => rp_mvt_ev act y y' S v k (γ ++ [i])) :=
        funext fun v => rp_mvt_ev_succ hγ v k
      rw [e, rp_mvt_dev_succ hγ]
      exact rp_mvt_hasDerivAt_angA (act γ) (f := fun i v => rp_mvt_ev act y y' S v k (γ ++ [i]))
        fun i => ih (γ ++ [i])

/-- Each word extends at most one child of `γ`: the children's stopped sums add up to at most the
stopped sum of `γ`. -/
lemma rp_mvt_sum_children (S : Finset (List α)) (f : List α → ℝ) (hf : ∀ σ, 0 ≤ f σ)
    (γ : List α) :
    ∑ i, ∑ σ ∈ S.filter (fun σ => γ ++ [i] <+: σ), f σ ≤
      ∑ σ ∈ S.filter (fun σ => γ <+: σ), f σ := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h : ∃ i, γ ++ [i] <+: σ
  · obtain ⟨i, hi⟩ := h
    have hγ : γ <+: σ := (List.prefix_append γ [i]).trans hi
    rw [if_pos hγ, Finset.sum_eq_single i]
    · rw [if_pos hi]
    · intro j _ hj
      rw [if_neg]
      intro hj'
      apply hj
      have hl : (γ ++ [j]).length = (γ ++ [i]).length := by simp
      have := (List.prefix_of_prefix_length_le hj' hi hl.le).eq_of_length hl
      simpa using this
    · intro h; exact absurd (Finset.mem_univ i) h
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => if_neg (h i)]
    split_ifs
    · exact hf σ
    · exact le_rfl

/-- **Route expansion of the derivative**: with `w = angDer` of the interpolating tree
`ev u (R − |·|) ·`, `pathW w γ · |dev u (R − |γ|) γ| ≤ Σ_{σ∈S, γ ≤ σ} pathW w σ · |y_σ − y'_σ|`. -/
lemma rp_mvt_dev_bound (R : ℕ) (u : ℝ) : ∀ (k : ℕ) (γ : List α), γ.length + k = R →
    pathW (angDer (fun δ => rp_mvt_ev act y y' S u (R - δ.length) δ)) γ *
        |rp_mvt_dev act y y' S u k γ| ≤
      ∑ σ ∈ S.filter (fun σ => γ <+: σ),
        pathW (angDer (fun δ => rp_mvt_ev act y y' S u (R - δ.length) δ)) σ * |y σ - y' σ| := by
  set w := angDer (fun δ => rp_mvt_ev act y y' S u (R - δ.length) δ) with hw
  have hw0 : ∀ δ j, 0 ≤ w δ j := fun δ j => angDer_nonneg _ δ j
  have hf0 : ∀ σ, 0 ≤ pathW w σ * |y σ - y' σ| := fun σ =>
    mul_nonneg (pathW_nonneg hw0 σ) (abs_nonneg _)
  have hmem : ∀ (k : ℕ) (γ : List α), γ ∈ S →
      pathW w γ * |rp_mvt_dev act y y' S u k γ| ≤
        ∑ σ ∈ S.filter (fun σ => γ <+: σ), pathW w σ * |y σ - y' σ| := by
    intro k γ hγ
    rw [rp_mvt_dev_mem hγ, abs_sub_comm]
    exact Finset.single_le_sum (f := fun σ => pathW w σ * |y σ - y' σ|) (fun σ _ => hf0 σ)
      (Finset.mem_filter.2 ⟨hγ, List.prefix_refl γ⟩)
  intro k
  induction k with
  | zero =>
    intro γ _
    by_cases hγ : γ ∈ S
    · exact hmem 0 γ hγ
    · rw [rp_mvt_dev_zero hγ, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun σ _ => hf0 σ
  | succ k ih =>
    intro γ hlen
    by_cases hγ : γ ∈ S
    · exact hmem (k + 1) γ hγ
    · have hysγ : rp_mvt_ev act y y' S u (R - γ.length) γ =
          angA (act γ) (fun j => rp_mvt_ev act y y' S u k (γ ++ [j])) := by
        rw [show R - γ.length = k + 1 by omega, rp_mvt_ev_succ hγ]
      have hysc : ∀ i, rp_mvt_ev act y y' S u (R - (γ ++ [i]).length) (γ ++ [i]) =
          rp_mvt_ev act y y' S u k (γ ++ [i]) := fun i => by
        rw [show R - (γ ++ [i]).length = k by
          simp only [List.length_append, List.length_singleton]; omega]
      have hwi : ∀ i, w γ i = |Real.tanh (angA (act γ) (fun j => rp_mvt_ev act y y' S u k (γ ++ [j])))
          * Real.tanh (rp_mvt_ev act y y' S u k (γ ++ [i]))| := fun i => by
        simp only [hw, angDer]
        rw [hysγ, hysc i]
      calc pathW w γ * |rp_mvt_dev act y y' S u (k + 1) γ|
          ≤ pathW w γ * ∑ i, w γ i * |rp_mvt_dev act y y' S u k (γ ++ [i])| := by
            refine mul_le_mul_of_nonneg_left ?_ (pathW_nonneg hw0 γ)
            rw [rp_mvt_dev_succ hγ]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl
              fun i _ => ?_))
            rw [abs_mul, abs_neg, hwi i]
        _ = ∑ i, pathW w (γ ++ [i]) * |rp_mvt_dev act y y' S u k (γ ++ [i])| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pathW_append_single]; ring
        _ ≤ ∑ i, ∑ σ ∈ S.filter (fun σ => γ ++ [i] <+: σ), pathW w σ * |y σ - y' σ| :=
            Finset.sum_le_sum fun i _ => ih (γ ++ [i])
              (by simp only [List.length_append, List.length_singleton]; omega)
        _ ≤ ∑ σ ∈ S.filter (fun σ => γ <+: σ), pathW w σ * |y σ - y' σ| :=
            rp_mvt_sum_children S _ hf0 γ

/-- The interpolating tree follows the angle recursion off `S`. -/
lemma rp_mvt_ys_rec (R : ℕ) (c : ℝ) (γ : List α) (hγ : γ.length < R)
    (hns : ∀ σ ∈ S, ¬ σ <+: γ) :
    rp_mvt_ev act y y' S c (R - γ.length) γ =
      angA (act γ) (fun i => rp_mvt_ev act y y' S c (R - (γ ++ [i]).length) (γ ++ [i])) := by
  have hγS : γ ∉ S := fun h => hns γ h (List.prefix_refl γ)
  have hk : R - γ.length = (R - (γ.length + 1)) + 1 := by omega
  simp only [List.length_append, List.length_singleton]
  rw [hk, rp_mvt_ev_succ hγS]

/-- The interpolating tree has the leaf values of `y` at the unstopped depth-`R` nodes. -/
lemma rp_mvt_ys_leaf (R : ℕ) (c : ℝ) (γ : List α) (hγ : γ.length = R)
    (hns : ∀ σ ∈ S, ¬ σ <+: γ) :
    rp_mvt_ev act y y' S c (R - γ.length) γ = y γ := by
  rw [hγ, Nat.sub_self, rp_mvt_ev_zero fun h => hns γ h (List.prefix_refl γ)]

/-- For `c ∈ [0,1]` the `S`-values of the interpolating tree lie between those of `y` and `y'`. -/
lemma rp_mvt_ys_mem (R : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (σ : List α) (hσ : σ ∈ S) :
    rp_mvt_ev act y y' S c (R - σ.length) σ ∈ Set.uIcc (y σ) (y' σ) := by
  rw [rp_mvt_ev_mem hσ, Set.mem_uIcc]
  rcases le_total (y σ) (y' σ) with h | h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

end Eval

/-- **RP-MVT** (node `rp_mvt`; verbatim restatement of the frozen statement
`CritFPTAS.SCRP.rp_mvt`, `SCRPNodes.lean:49`).

Sources. heat.md §4, (H11): "Throughout an interpolation of pin data use the activity as the
square of a linear interpolation of its old and new square roots … apply the chain rule through
depth `k−1`"; (H12): "To bound the change along the interpolation for a single label, the incoming
angular derivative from any one child is at most `β<1` … the logarithm of the product on the first
steps changes by at most a constant"; C-3 Lemma F: "The angle chain rule gives
`∂Y_{v_t}/∂Y_{v_{t+1}} = −√(p_{v_t}p_{v_{t+1}})`"; G3 S4: "`|Δ_zM| ≤ C Σ_{occurrences γ→z}
∏_{t ≤ |γ|−C₀} a_t(γ)`, where `a_t` is the absolute angular derivative".

Proof: the mean value theorem for the interpolating evaluator (module docstring). The hypotheses
`hS` and `hSR` of the frozen statement are not needed. -/
theorem rp_mvt {α : Type*} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
    (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
    (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y γ = angA (act γ) (fun i => y (γ ++ [i])))
    (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
    (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) :
    ∃ ys : List α → ℝ,
      (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
      (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
      (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
      |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| := by
  -- `hS` and `hSR` are part of the frozen statement but not needed by the proof
  have _ := hS
  have _ := hSR
  -- the mean value theorem on `u ↦ ev u R []`
  have hder : ∀ v, HasDerivAt (fun u => rp_mvt_ev act y y' S u R [])
      (rp_mvt_dev act y y' S v R []) v := fun v => rp_mvt_ev_hasDerivAt v R []
  have hcont : ContinuousOn (fun u => rp_mvt_ev act y y' S u R []) (Set.Icc 0 1) :=
    fun v _ => (hder v).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => rp_mvt_ev act y y' S u R [])
    (fun v => rp_mvt_dev act y y' S v R []) zero_lt_one hcont (fun v _ => hder v)
  have hroot : ∀ σ ∈ S, σ <+: ([] : List α) → σ = [] := fun σ _ h => List.prefix_nil.1 h
  have hg0 : rp_mvt_ev act y y' S 0 R [] = y [] :=
    rp_mvt_ev_endpoint R y 0 (fun σ _ => by ring) hy (fun _ _ _ => rfl) R [] (by simp) hroot
  have hg1 : rp_mvt_ev act y y' S 1 R [] = y' [] :=
    rp_mvt_ev_endpoint R y' 1 (fun σ _ => by ring) hy' hleaf R [] (by simp) hroot
  simp only [sub_zero, div_one, hg0, hg1] at hslope
  refine ⟨fun δ => rp_mvt_ev act y y' S c (R - δ.length) δ,
    fun γ hγ hns => rp_mvt_ys_rec R c γ hγ hns,
    fun γ hγ hns => rp_mvt_ys_leaf R c γ hγ hns,
    fun σ hσ => rp_mvt_ys_mem R hc.1.le hc.2.le σ hσ, ?_⟩
  -- the route expansion at the root
  have hb := rp_mvt_dev_bound (act := act) (y := y) (y' := y') (S := S) R c R [] (by simp)
  rw [pathW_nil, one_mul,
    Finset.filter_true_of_mem (fun σ _ => List.nil_prefix)] at hb
  calc |y [] - y' []| = |rp_mvt_dev act y y' S c R []| := by rw [hslope, abs_sub_comm]
    _ ≤ _ := hb

end CritFPTAS.SCRP.N

namespace CritFPTAS.SCRP

open CritFPTAS.SCAng

/-- **RP-MVT** (frozen statement `CritFPTAS.SCRP.rp_mvt`, `SCRPNodes.lean:49`, verbatim), under the
name requested by the prover task: `N.rp_mvt`. -/
theorem rp_mvt_proof {α : Type*} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
    (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
    (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y γ = angA (act γ) (fun i => y (γ ++ [i])))
    (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
    (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) :
    ∃ ys : List α → ℝ,
      (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
      (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
      (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
      |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| :=
  N.rp_mvt R act y y' S hS hSR hy hy' hleaf

end CritFPTAS.SCRP
