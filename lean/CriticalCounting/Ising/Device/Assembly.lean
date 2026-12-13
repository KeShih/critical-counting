import CriticalCounting.Ising.Device.Retained
import CriticalCounting.Ising.TapeBridge

/-!
# The coefficient device, step (e): assembly into the Ising algorithm (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 199–205, 233–237):

> A local uniform loss `δ` costs at most `|V(G̃)| δ` when first injected into `M`. With `O(K)`
> nodes, exponentially precise local arithmetic in `K + log(n/ε)` is sufficient. [...]
> After assembling normalized proposals, enforce the true ancestor masks by binary label
> comparisons across tapes. Multiply the retained component masses, restore `ξ^{−k}`, and sum the
> at most `4^k` shapes at each order. Actual signed parameters are recovered by bounded per-edge
> factors `t_e/w_e`.

## The device

At the query `(U, x)` and order `k + 1` the device outputs
`devValue = ∑_{s ∈ layer k} m(s, x) · est(s)`, where `m` are the retained (downward rounded)
component masses (`Retained.lean`) and `est(s)` estimates the normalized retained expectation
`normExp s = E_{ν_s}[(−1)^k · 1[masks] · ∏ t_e/w_e]` (`ν_s` the product of the locally normalized
component laws, `normalized_ret`). The paper computes `est` by Appendix A, *locally normalized
component tapes* (Tape 2).

* `shape_term_eq` (step (c)): the term of shape `s` is `ξ^{−(k+1)} · (ξ^{k+1} exactMass) · E_ν[obs]`.
* `device_error`: `|devValue − [z^{k+1}] B_W(x)| ≤ ∑_s m(s,x) |est s − normExp s| +
  ∑_s (exactMass(s,x) − m(s,x))` — exact.
* `exact_device_inputs`: exact masses and exact expectations satisfy the computational inputs
  (non-vacuity).
* `shape_bias_thinned`: a further pointwise thinning of the retained measure (the cap on the
  logarithmic counters) adds only the omitted retained mass to the bias.
* `deficit_budget`, `tape_budget`, `device_accurate`: with the precisions `devLoss` (local rounding)
  and `devTape` (Tape 2), both `η · ξ^K / (4^K · poly(K, |V(G̃)|))`, the device is within `η`.
* `portExpansion_algorithm_eps_of_device` (**the end-to-end theorem**): the Ising algorithm with
  the device in place of the oracle has `|log Ẑ − log Z_I(G)| ≤ ε`, given at every query the named
  hypotheses below.

## Remaining inputs (named `Prop`s)

* `Tape2Accurate`: accuracy of the Tape-2 estimates of `normExp` (Appendix A, "Locally normalized
  component tapes"; not formalized).
* `DeficitPropagation`: dominated masses with local losses `≤ δ` have root deficit
  `≤ ξ^{−(|s|+1)} (|s|+1)(|V(G̃)|+1) δ` — the paper's loss propagation (4) combined with the
  stability step.
* `MassMajorized`: `ξ^{|s|+1} exactMass(s, ·) ≤ 1/8`.

Both are **derived** in `Propagation.lean` (`deficitPropagation_of`, `massMajorized_of`,
`portExpansion_algorithm_eps_of_device_polymer`) from the polymer forms of the stability
super-solution and of (4); `Stability/` and `Loss.lean` prove these for oriented cycle *words*,
and the 2-to-1 translation between simple cycles and oriented words is the remaining interface.

## Why not `TapeBridge` plans

`trivialAtom` / `tapeBridge_hypothesis_trivial`: the hypothesis of
`portExpansion_algorithm_eps_of_tapes` is satisfied, for every graph, by plans of a **single atom
with zero tape nodes, zero pair factors and zero load** whose weight is the exact coefficient.
So the plan interface carries no information about the computation unless the weights are pinned
down; bounding plan length, weights `≤ ξ^{−k}` and tape sizes does not change this when the
coefficients are small. Moreover, the paper's device is not a weighted sum of *single* binary
Markov-forest integrals with polynomial alphabets and weights `≤ ξ^{−k}`: a child component enters
a single Markov forest unnormalized, so the parent's launch weight `m(child)` is counted twice;
cancelling it needs a factor `1/compHat(child, entry)` at every child entry, i.e. (after scaling to
modulus one) a product of local normalization floors `e^{O(K)}` per component, `e^{O(K·k)}`
overall — quasi-polynomial. Launching children with mass-free weights instead costs a factor
exponential in the cycle length (the product of the local denominators `D_v`), or `|V|` per child.
The paper avoids exactly this with Tape 2 ("without ever paying a product of local normalization
floors"). `tapes_bias_of_device` records the composition for plans whose target is the retained
device value.

## Deviations

* No cost model: `m`, `est` are real numbers; their computation is not formalized.
* The ratio lower bound, truncation order and oracle tolerance are those of
  `portExpansion_algorithm_eps_of_oracle`.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Device

open WeightedMultigraph AncestorMask PlaneShape

section Generic

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)

/-- The retained (unnormalized) observation sum of shape `s`. -/
def keptSum (w : E → ℝ) (m : PlaneShape → V → ℝ) (x : V) (k : ℕ) (s : PlaneShape) : ℝ :=
  ∑ T ∈ candidates H ord W x s, treeWt ord (retφ H ord W w m) s x T * obs H ord w x k T

/-- The normalized retained expectation `E_{ν_s}[obs]` (`0` if the retained mass is `0`). -/
def normExp (w : E → ℝ) (m : PlaneShape → V → ℝ) (x : V) (k : ℕ) (s : PlaneShape) : ℝ :=
  keptSum H ord W w m x k s / m s x

/-- The device value at order `k + 1`: retained root masses times the estimates. -/
def devValue (m : PlaneShape → V → ℝ) (est : PlaneShape → ℝ) (x : V) (k : ℕ) : ℝ :=
  ∑ s ∈ layer k, m s x * est s

/-- **Remaining input (Appendix A, Tape 2).** The estimates are within `δ` of the normalized
retained expectations at every shape of the order. -/
def Tape2Accurate (w : E → ℝ) (m : PlaneShape → V → ℝ) (x : V) (k : ℕ)
    (est : PlaneShape → ℝ) (δ : ℝ) : Prop :=
  ∀ s ∈ layer k, |est s - normExp H ord W w m x k s| ≤ δ

/-- **Remaining input (§1.4, loss propagation (4) + stability step).** For every dominated choice
of retained masses with local rounding losses at most `δ`, the root deficit of a shape `s` at a
residual vertex is at most `ξ^{−(|s|+1)} (|s|+1)(N+1) δ`. -/
def DeficitPropagation (w : E → ℝ) (ξ : ℝ) (N : ℕ) : Prop :=
  ∀ m : PlaneShape → V → ℝ, Dominated H ord W w m → ∀ δ : ℝ, 0 ≤ δ →
    (∀ a c, compHat H ord W w m a c - m a c ≤ δ) →
    ∀ s : PlaneShape, ∀ x ∈ W,
      exactMass H ord W w s x - m s x ≤ (ξ⁻¹) ^ (s.nodes + 1) * ((s.nodes + 1) * ((N : ℝ) + 1) * δ)

/-- **Remaining input (§1.4, majorization by the stability limit `T* ≤ 1/8`).** -/
def MassMajorized (w : E → ℝ) (ξ : ℝ) : Prop :=
  ∀ s c, ξ ^ (s.nodes + 1) * exactMass H ord W w s c ≤ 1 / 8

variable {H ord W}

theorem mul_normExp {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (x : V) (k : ℕ) (s : PlaneShape) :
    m s x * normExp H ord W w m x k s = keptSum H ord W w m x k s := by
  by_cases h : m s x = 0
  · have hz : ∀ T ∈ candidates H ord W x s, treeWt ord (retφ H ord W w m) s x T = 0 := by
      have hsum := sum_treeWt H ord W (retφ H ord W w m) s x
      rw [cmass_ret hm, h] at hsum
      exact (sum_eq_zero_iff_of_nonneg fun T _ => (treeWt_ret_le hw0 hm s x T).1).1 hsum
    rw [h, zero_mul, keptSum]
    exact (sum_eq_zero fun T hT => by rw [hz T hT, zero_mul]).symm
  · rw [normExp, mul_div_cancel₀ _ h]

/-- **Step (c), exact form.** The term of shape `s` (with `k` descendants) is the unrestricted
mass times the normalized expectation of the bounded observation, and with a discount `ξ` per
component: `ξ^{−(k+1)} · (ξ^{k+1} exactMass s x) · E_ν[obs]`. -/
theorem shape_term_eq {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) (x : V) (k : ℕ) (s : PlaneShape)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T =
      (ξ⁻¹) ^ (k + 1) * (ξ ^ (k + 1) * exactMass H ord W w s x) *
        normExp H ord W w (exactMass H ord W w) x k s := by
  have hw0 : ∀ e, 0 ≤ w e := fun e => (abs_nonneg _).trans (hw e)
  have hm := dominated_exact (H := H) (ord := ord) (W := W) hw0
  have hb := shape_bias hw0 hm s x (obs H ord w x k) (fun T _ => abs_obs_le H ord hw x k T)
  rw [sub_self] at hb
  have heq : keptSum H ord W w (exactMass H ord W w) x k s =
      ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ, one_pow, one_mul, mul_normExp hw0 hm, heq]

/-- **Truncated (capped) retained laws.** If the tapes further thin the retained measure pointwise
(the paper's cap on the logarithmic counters), the bias is the root deficit plus the omitted
retained mass; no structure of the thinning is needed. -/
theorem shape_bias_thinned {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (x : V) (k : ℕ) (s : PlaneShape)
    (kept : (_ : Finset E) × CycleForest E → ℝ)
    (hk : ∀ T ∈ candidates H ord W x s,
      0 ≤ kept T ∧ kept T ≤ treeWt ord (retφ H ord W w m) s x T) :
    |∑ T ∈ candidates H ord W x s, kept T * obs H ord w x k T -
        ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T| ≤
      (exactMass H ord W w s x - m s x) +
        (m s x - ∑ T ∈ candidates H ord W x s, kept T) := by
  have hw0 : ∀ e, 0 ≤ w e := fun e => (abs_nonneg _).trans (hw e)
  have h := WalkNorm.RetainedBudget.signed_deficit (candidates H ord W x s) (fun T => envW w T)
    kept (obs H ord w x k)
    (fun T hT => (hk T hT).2.trans ((treeWt_ret_le hw0 hm s x T).2.trans_eq
      (treeWt_env H ord W w hT))) (fun T _ => abs_obs_le H ord hw x k T)
  have he : ∑ T ∈ candidates H ord W x s, envW w T = exactMass H ord W w s x := by
    rw [exactMass, ← sum_treeWt]
    exact sum_congr rfl fun T hT => (treeWt_env H ord W w hT).symm
  rw [he] at h
  have hsum : ∀ (f : (_ : Finset E) × CycleForest E → ℝ),
      ∑ T ∈ candidates H ord W x s, obs H ord w x k T * f T =
        ∑ T ∈ candidates H ord W x s, f T * obs H ord w x k T :=
    fun f => sum_congr rfl fun T _ => mul_comm _ _
  rw [hsum kept, hsum (fun T => envW w T)] at h
  linarith

/-- **Exact error decomposition of the device.** -/
theorem device_error (hord : H.IsOrientation ord) {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e)
    (hw0 : ∀ e, 0 < w e) {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (est : PlaneShape → ℝ) (x : V) (k : ℕ) :
    |devValue m est x k - coeff (k + 1) (H.Bser W x)| ≤
      ∑ s ∈ layer k, m s x * |est s - normExp H ord W w m x k s| +
        ∑ s ∈ layer k, (exactMass H ord W w s x - m s x) := by
  have hw0' : ∀ e, 0 ≤ w e := fun e => (hw0 e).le
  rw [coeff_succ_eq_sum_obs H ord hord (fun e => (hw0 e).ne'), devValue, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have hb := shape_bias hw0' hm s x (obs H ord w x k) (fun T _ => abs_obs_le H ord hw x k T)
  have hmn := mul_normExp hw0' hm x k s
  have hsplit : m s x * est s - ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T =
      m s x * (est s - normExp H ord W w m x k s) +
        (keptSum H ord W w m x k s -
          ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T) := by
    rw [← hmn]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hb)
  rw [abs_mul, abs_of_nonneg (hm s x).1]

/-- The deficit budget at one order: at most `4^k` shapes, each paying its propagated deficit. -/
theorem deficit_budget {w : E → ℝ} {ξ : ℝ} {N : ℕ} (hP : DeficitPropagation H ord W w ξ N)
    (hξ : 0 < ξ) {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hloss : ∀ a c, compHat H ord W w m a c - m a c ≤ δ) {x : V} (hx : x ∈ W) (k : ℕ) :
    ∑ s ∈ layer k, (exactMass H ord W w s x - m s x) ≤
      4 ^ k * ((ξ⁻¹) ^ (k + 1) * ((k + 1) * ((N : ℝ) + 1) * δ)) := by
  calc ∑ s ∈ layer k, (exactMass H ord W w s x - m s x)
      ≤ ∑ _s ∈ layer k, (ξ⁻¹) ^ (k + 1) * ((k + 1) * ((N : ℝ) + 1) * δ) := by
        refine sum_le_sum fun s hs => ?_
        have h := hP m hm δ hδ hloss s x hx
        rw [mem_layer.mp hs] at h
        exact_mod_cast h
    _ = (layer k).card * ((ξ⁻¹) ^ (k + 1) * ((k + 1) * ((N : ℝ) + 1) * δ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_layer_le k) (by positivity)

/-- The Tape-2 budget at one order: masses at most `ξ^{−(k+1)}/8`, at most `4^k` shapes. -/
theorem tape_budget {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) {ξ : ℝ} (hMaj : MassMajorized H ord W w ξ)
    (hξ : 0 < ξ) {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m) (x : V) (k : ℕ)
    (est : PlaneShape → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hacc : Tape2Accurate H ord W w m x k est δ) :
    ∑ s ∈ layer k, m s x * |est s - normExp H ord W w m x k s| ≤
      4 ^ k * ((ξ⁻¹) ^ (k + 1) / 8 * δ) := by
  calc ∑ s ∈ layer k, m s x * |est s - normExp H ord W w m x k s|
      ≤ ∑ _s ∈ layer k, (ξ⁻¹) ^ (k + 1) / 8 * δ := by
        refine sum_le_sum fun s hs => ?_
        have hk := mem_layer.mp hs
        have h1 : m s x ≤ (ξ⁻¹) ^ (k + 1) / 8 := by
          have h2 := mass_le_exact hw0 hm s x
          have h3 := hMaj s x
          rw [hk] at h3
          have hp : 0 < ξ ^ (k + 1) := pow_pos hξ _
          have h4 : exactMass H ord W w s x ≤ 1 / 8 / ξ ^ (k + 1) := by
            rw [le_div_iff₀ hp]
            linarith [mul_comm (ξ ^ (k + 1)) (exactMass H ord W w s x)]
          calc m s x ≤ _ := h2.trans h4
            _ = (ξ⁻¹) ^ (k + 1) / 8 := by rw [inv_pow]; ring
        exact mul_le_mul h1 (hacc s hs) (abs_nonneg _) (by positivity)
    _ = (layer k).card * ((ξ⁻¹) ^ (k + 1) / 8 * δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_layer_le k) (by positivity)

end Generic

/-- **Non-vacuity of the computational inputs.** Exact masses and exact normalized expectations
satisfy `Dominated`, every local-loss bound and every `Tape2Accurate` bound (so only the two
analytic inputs `DeficitPropagation`, `MassMajorized` carry content about the graph). -/
theorem exact_device_inputs {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V} {w : E → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (x : V) (k : ℕ) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    Dominated H ord W w (exactMass H ord W w) ∧
      (∀ a c, compHat H ord W w (exactMass H ord W w) a c - exactMass H ord W w a c ≤ δ) ∧
      Tape2Accurate H ord W w (exactMass H ord W w) x k
        (normExp H ord W w (exactMass H ord W w) x k) δ' :=
  ⟨dominated_exact hw0, fun a c => by rw [compHat_exact, sub_self]; exact hδ,
    fun s _ => by rw [sub_self, abs_zero]; exact hδ'⟩

/-! ### Precisions -/

/-- Local rounding precision of the component masses. -/
def devLoss (K N : ℕ) (ξ η : ℝ) : ℝ := η * ξ ^ K / (4 * 4 ^ K * ((K : ℝ) + 1) * ((N : ℝ) + 1))

/-- Precision of the Tape-2 estimates of the normalized expectations. -/
def devTape (K : ℕ) (ξ η : ℝ) : ℝ := η * ξ ^ K / 4 ^ K

lemma scale_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) {k K : ℕ} (hk : k + 1 ≤ K) :
    (4 : ℝ) ^ k * (ξ⁻¹) ^ (k + 1) ≤ 4 ^ K * (ξ⁻¹) ^ K := by
  have h1 : (1 : ℝ) ≤ ξ⁻¹ := one_le_inv₀ hξ |>.mpr hξ1
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ h1 hk)
    (by positivity) (by positivity)

/-- **The device is within `η`** at every order `k + 1 ≤ K`, with local precision `devLoss` and
Tape-2 precision `devTape`. -/
theorem device_accurate {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
    (hord : H.IsOrientation ord) {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e)
    {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 < η) {N K : ℕ}
    (hP : DeficitPropagation H ord W w ξ N) (hMaj : MassMajorized H ord W w ξ)
    {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (hloss : ∀ a c, compHat H ord W w m a c - m a c ≤ devLoss K N ξ η)
    {x : V} (hx : x ∈ W) {k : ℕ} (hk : k + 1 ≤ K) (est : PlaneShape → ℝ)
    (hacc : Tape2Accurate H ord W w m x k est (devTape K ξ η)) :
    |devValue m est x k - coeff (k + 1) (H.Bser W x)| ≤ η := by
  have hδ1 : 0 ≤ devLoss K N ξ η := by unfold devLoss; positivity
  have hδ2 : 0 ≤ devTape K ξ η := by unfold devTape; positivity
  have he := device_error hord hw hw0 hm est x k
  have hd := deficit_budget hP hξ hm hδ1 hloss hx k
  have ht := tape_budget (fun e => (hw0 e).le) hMaj hξ hm x k est hδ2 hacc
  have hs := scale_le hξ hξ1 hk
  have hS : 0 ≤ (4 : ℝ) ^ k * (ξ⁻¹) ^ (k + 1) := by positivity
  have hkK : ((k : ℝ) + 1) ≤ (K : ℝ) + 1 := by
    have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
    linarith
  -- the two budgets, bounded with the largest scale
  have h1 : (4 : ℝ) ^ k * ((ξ⁻¹) ^ (k + 1) * ((k + 1) * ((N : ℝ) + 1) * devLoss K N ξ η)) ≤
      η / 4 := by
    have e1 : (4 : ℝ) ^ k * ((ξ⁻¹) ^ (k + 1) * ((k + 1) * ((N : ℝ) + 1) * devLoss K N ξ η)) =
        ((4 : ℝ) ^ k * (ξ⁻¹) ^ (k + 1)) * ((k + 1) * ((N : ℝ) + 1) * devLoss K N ξ η) := by ring
    rw [e1]
    calc _ ≤ ((4 : ℝ) ^ K * (ξ⁻¹) ^ K) * (((K : ℝ) + 1) * ((N : ℝ) + 1) * devLoss K N ξ η) := by
          refine mul_le_mul hs (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkK
            (by positivity)) hδ1) (by positivity) (by positivity)
      _ = η / 4 := by
          unfold devLoss
          rw [inv_pow]
          have hA : ξ ^ K ≠ 0 := pow_ne_zero _ hξ.ne'
          field_simp
  have h2 : (4 : ℝ) ^ k * ((ξ⁻¹) ^ (k + 1) / 8 * devTape K ξ η) ≤ η / 8 := by
    have e2 : (4 : ℝ) ^ k * ((ξ⁻¹) ^ (k + 1) / 8 * devTape K ξ η) =
        ((4 : ℝ) ^ k * (ξ⁻¹) ^ (k + 1)) * devTape K ξ η / 8 := by ring
    rw [e2]
    calc _ ≤ ((4 : ℝ) ^ K * (ξ⁻¹) ^ K) * devTape K ξ η / 8 := by
          gcongr
      _ = η / 8 := by
          unfold devTape
          rw [inv_pow]
          have hA : ξ ^ K ≠ 0 := pow_ne_zero _ hξ.ne'
          field_simp
  linarith

/-! ### `TapeBridge` plans carry no information without pinned weights -/

/-- A weighted atom with no tape nodes and no pair factors: its exact value is its weight. -/
def trivialAtom (v : ℝ) : TapeBridge.Atom where
  n := 0
  s := 0
  r := 0
  wt := v
  tree := { par := fun i => i.elim0, par_lt := fun i => i.elim0, κ := fun i => i.elim0,
            κ_nonneg := fun i => i.elim0, κ_sum := fun i => i.elim0 }
  fs := fun i => i.elim0

theorem trivialAtom_val (v : ℝ) : (trivialAtom v).val = v := by
  have h1 : Integration.Tapes.prodFactors (fun i => ((trivialAtom v).fs i).toFactor) =
      fun _ => (1 : ℝ) := by
    funext x
    exact Fin.prod_univ_zero _
  rw [TapeBridge.Atom.val, Integration.Tapes.MarkovForest.integralFactors, h1,
    Integration.Tapes.MarkovForest.integral_const, mul_one]
  rfl

theorem trivialAtom_load (v : ℝ) : (trivialAtom v).load = 0 := by
  simp [TapeBridge.Atom.load, trivialAtom]

/-- **The plan hypothesis of `portExpansion_algorithm_eps_of_tapes` is trivially satisfiable**:
the one-atom plan with zero tape nodes, zero pair factors and zero load, whose weight is the exact
coefficient, has bias `0`. -/
theorem tapeBridge_hypothesis_trivial {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : WeightedMultigraph V E) (U : Finset V) (x : V) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    let plan := [trivialAtom (coeff k (H.Bser U x))]
    |TapeBridge.target plan - coeff k (H.Bser U x)| ≤ η / 2 ∧ TapeBridge.load plan = 0 ∧
      plan.length = 1 ∧ ∀ a ∈ plan, a.n = 0 ∧ a.r = 0 := by
  intro plan
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [plan, TapeBridge.target, trivialAtom_val]; positivity
  · simp [plan, TapeBridge.load, trivialAtom_load]
  · intro a ha
    simp only [plan, List.mem_singleton] at ha
    subst ha
    exact ⟨rfl, rfl⟩

/-! ### The port expansion -/

section Port

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The paper's positive envelope on the port expansion: `1` on internal edges, `1/d` on
external edges. -/
def envPort (G : SimpleGraph V) (Δ : ℕ) : (V × Fin (Δ - 1)) ⊕ G.edgeSet → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => 1 / ((Δ : ℝ) - 1))

lemma envPort_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) (e : (V × Fin (Δ - 1)) ⊕ G.edgeSet) :
    0 < envPort G Δ e := by
  have : (2 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  cases e <;> simp [envPort]; linarith

lemma abs_t_le_envPort (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1)) (e : (V × Fin (Δ - 1)) ⊕ G.edgeSet) :
    |(portExpansion t P).t e| ≤ envPort G Δ e := by
  cases e with
  | inl p => simp [portExpansion, expand, envPort]
  | inr e => simpa [portExpansion, expand, envPort, ofSimpleGraph] using ht e.1 e.2

/-- **The end-to-end Ising algorithm with the coefficient device** (§1.2–§1.4): at the query
`(U, x)` and order `j`, the oracle is `∑_{s ∈ layer (j−1)} m_U(s, x) · est_U(x, j−1, s)`.
If at every query the retained masses are dominated with local precision `devLoss`, the
Tape-2 estimates have precision `devTape`, and the two analytic inputs `DeficitPropagation`,
`MassMajorized` hold, then `|log Ẑ − log Z_I(G)| ≤ ε`. 

Review note: this is a conditional correctness theorem. `Tape2Accurate` plays the role of the
Appendix A oracle and, like `Dominated` and the local-loss bound, is satisfied by the exact
(exponential-time) values (`exact_device_inputs`); with those values the theorem reduces to
`portExpansion_algorithm_eps_of_oracle`. Its content is the bias accounting of §1.4. It is not
Theorem 1 with the numerical device: the Tape-2 computation and its cost are not formalized. The
retained law here is the uniform rescaling `retφ`, not the paper's capped/thinned tape law, so the
paper's Tape-2 guarantee for the law it actually samples does not directly discharge
`Tape2Accurate`. -/
theorem portExpansion_algorithm_eps_of_device [Nonempty V] (t : Sym2 V → ℝ) {Δ : ℕ}
    (P : PortAssignment G Δ) (hΔ : 3 ≤ Δ) (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (ord : V × Fin Δ → Finset ((V × Fin (Δ - 1)) ⊕ G.edgeSet) → List (V × Fin Δ))
    (hord : (portExpansion t P).IsOrientation ord) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (m : Finset (V × Fin Δ) → PlaneShape → V × Fin Δ → ℝ)
    (est : Finset (V × Fin Δ) → V × Fin Δ → ℕ → PlaneShape → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order) :
    let K := truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    let η := oracleTol K (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    let N := Fintype.card (V × Fin Δ)
    (∀ p ∈ queries univ order,
      Dominated (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) ∧
      (∀ a c, compHat (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) a c - m p.1 a c ≤
        devLoss K N ξ η) ∧
      (∀ k, k + 1 ≤ K → Tape2Accurate (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) p.2 k
        (est p.1 p.2 k) (devTape K ξ η)) ∧
      DeficitPropagation (portExpansion t P) ord p.1 (envPort G Δ) ξ N ∧
      MassMajorized (portExpansion t P) ord p.1 (envPort G Δ) ξ) →
    let orc := fun U x j => devValue (m U) (est U x (j - 1)) x (j - 1)
    0 < algorithm orc K order ∧
      |Real.log (algorithm orc K order) - Real.log (ZSimple G t)| ≤ ε := by
  intro K η N h orc
  have hη : 0 < η := by
    have hρ := ratioConst_pos hΔ
    have hn := Fintype.card_pos (α := V)
    have hd : 0 < Δ := by omega
    unfold η oracleTol
    positivity
  apply portExpansion_algorithm_eps_of_oracle t P hΔ ht orc hε hε1 order hnd hall
  intro p hp j hj1 hjK
  obtain ⟨hm, hloss, hacc, hP, hMaj⟩ := h p hp
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hx : p.2 ∈ p.1 ∨ p.2 ∉ p.1 := em _
  change |devValue (m p.1) (est p.1 p.2 k) p.2 k -
    coeff (k + 1) ((portExpansion t P).Bser p.1 p.2)| ≤ η
  rcases hx with hx | hx
  · exact device_accurate hord (abs_t_le_envPort t P ht) (envPort_pos hΔ) hξ hξ1 hη hP hMaj hm
      hloss hx hjK (est p.1 p.2 k) (hacc k hjK)
  · -- outside the residual both sides vanish: no polymer passes through `x`
    have hpoly : (portExpansion t P).polymersThrough p.2 p.1 = ∅ := by
      ext C
      simp only [Finset.notMem_empty, iff_false]
      intro hC
      have hCU := mem_polymersThrough.1 hC
      exact hx (subset_inside_iff.1 hCU.1 hCU.2.2.1)
    have hcoeff := coeff_succ_eq_sum_obs (portExpansion t P) ord hord
      (fun e => (envPort_pos hΔ e).ne') p.1 p.2 k
    have hc0 : coeff (k + 1) ((portExpansion t P).Bser p.1 p.2) = 0 := by
      rw [hcoeff]
      refine sum_eq_zero fun s _ => ?_
      rw [candidates, hpoly, Finset.sigma_eq_empty.2 (fun _ h => absurd h (Finset.notMem_empty _)), sum_empty]
    have hm0 : ∀ s, m p.1 s p.2 = 0 := by
      intro s
      have h2 := (hm s p.2).2
      have h3 : compHat (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) s p.2 = 0 := by
        simp [compHat, hpoly]
      exact le_antisymm (h3 ▸ h2) (hm s p.2).1
    rw [devValue, hc0]
    simp only [hm0, zero_mul, sum_const_zero, sub_zero, abs_zero]
    exact hη.le

/-- **`TapeBridge` composition.** Plans whose exact target is the retained device value (the
paper's Tape 2 output without its numerical error) meet the half-tolerance premise of
`portExpansion_algorithm_eps_of_tapes`, given the deficit budget. -/
theorem tapes_bias_of_device {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
    (hord : H.IsOrientation ord) {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e)
    {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m) (x : V) (k : ℕ)
    (plan : List TapeBridge.Atom)
    (hplan : TapeBridge.target plan = ∑ s ∈ layer k, keptSum H ord W w m x k s) {η : ℝ}
    (hbudget : ∑ s ∈ layer k, (exactMass H ord W w s x - m s x) ≤ η / 2) :
    |TapeBridge.target plan - coeff (k + 1) (H.Bser W x)| ≤ η / 2 := by
  have he := device_error hord hw hw0 hm (normExp H ord W w m x k) x k
  simp only [sub_self, abs_zero, mul_zero, sum_const_zero, zero_add] at he
  have hv : devValue m (normExp H ord W w m x k) x k = ∑ s ∈ layer k, keptSum H ord W w m x k s :=
    sum_congr rfl fun s _ => mul_normExp (fun e => (hw0 e).le) hm x k s
  rw [hv, ← hplan] at he
  exact he.trans hbudget

end Port

end CriticalCounting.Ising.Device
