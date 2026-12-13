import CriticalCounting.Integration.Ratio
import CriticalCounting.Integration.Tapes.Messages
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Locally normalized component tapes: the unary bottom-up oracle (Tape 2)

Formalizes (precision only) the first part of the paragraph "Locally normalized component
tapes" of Appendix A of *Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Now let a rooted tree of components have entry labels `x` and a specified root entry law.
> Given entry `x`, component `a` uses a raw positive Markov tree `P_a^x`, and has the normalized
> law `dν_a^x = h_a^x dP_a^x / Q_a^x`, `Q_a^x = E_{P_a^x} h_a^x ≥ e^{−CE}`   (Tape 2)
> where `0 ≤ h_a^x ≤ 1` … each child is launched exactly once and a single local state gives its
> launch and entry label. Conditional on the parent tape, children draw independently at their
> indicated entries. …
> First, a unary product admits a bottom-up oracle. Insert each child's conditional expectation
> at its launch state, taking value one when inactive, and integrate these unary terms with
> `h_a^x` by the preceding lemma. Divide by the one local `Q_a^x` and clip approximate
> conditional means to the closed unit disk. Comparing products on the true normalized tape
> shows earlier child errors add (every child occurs once); they are not multiplied by that
> local division.

## Setting (`CompTapes`)

Components `Fin C` with a parent map (`par a = some p → p < a`; several roots allowed); entry
labels `X`; a common finite tape space `Ω`. For component `a` and entry `x`: raw weights
`P a x ≥ 0`, acceptance `0 ≤ h a x ≤ 1` with `Q a x = ∑_ω P h > 0`, observation
`obs a x : Ω → 𝕜` with `‖obs‖ ≤ 1` (the product of the unary observations of the component,
`𝕜 = ℝ` or `ℂ`), and for each component `c` the map `ent c : Ω → Option X` reading, from the
tape of the parent of `c`, the entry label of `c` (`none`: inactive).

* `trueV a x`: the conditional expectation, under the component-tree law given entry `x` at
  `a`, of the product of all observations in the subtree of `a`:
  `trueV a x = E_{ν_a^x}[obs · ∏_{c child} lift(trueV c)(ent c)]`, `lift v none = 1`.
  This recursion is the defining conditional-independence structure of the component-tree law
  for products of local observations ("conditional on the parent tape, children draw
  independently at their indicated entries").
* `orc numer den a x = clip(numer a x (child table) / den a x)`: the bottom-up oracle, given
  local integrators `numer` (the raw integral `E_P[h · obs · ∏_c lift(v_c)(ent c)]` for a child
  table `v`) and `den` (for `Q`); `clip` projects onto the closed unit disk.
* `act π b x`: the probability, under the true law with root entry laws `π`, that component `b`
  is launched with entry `x`.

## Main results

* `norm_clip_sub_le`: clipping is non-expansive towards points of the unit disk.
* `clip_ratio_le`: `‖clip(Ñ/Q̃) − N/Q‖ ≤ 4δ/Q` whenever `|Q̃ − Q| ≤ δ`, `‖Ñ − N‖ ≤ δ`,
  `‖N‖ ≤ Q`, `Q > 0` (no smallness of `δ` needed, thanks to clipping; via (Tape 3)).
* `norm_prod_sub_prod_le`: `‖∏ a − ∏ b‖ ≤ ∑ ‖a_i − b_i‖` on the unit disk.
* `orc_local_error`: **one component**:
  `‖orc a x − trueV a x‖ ≤ 4δ_a^x/Q_a^x + E_{ν_a^x}[∑_c ‖lift(orc c) − lift(trueV c)‖(ent c)]`;
  child errors enter with the normalized law `ν_a^x` (total weight one), not divided by `Q`.
* `orc_total_error`: **errors add over the components**:
  `∑_{roots} ∑_x π(x) ‖orc − trueV‖ ≤ ∑_b ∑_x act π b x · 4 δ_b^x / Q_b^x`.
* `orc_total_error_rel`: with relative local tolerances `δ ≤ η Q` and root laws of mass `≤ 1`,
  the total error is `≤ 4 C η` (`C` components): no product of local normalization floors.

## Deviations from the paper

* The component-tree law enters through the recursion `trueV` (conditional independence of the
  children given the parent tape). `JointLaw.lean` proves, for real observations, that `trueV` is
  the conditional expectation under the explicit joint law, which is itself a Markov forest over
  the components (`CompTapes.integral_cforest`).
* A common tape space `Ω` for all components; the raw tapes and the locality of `ent` (a single
  launch state) are not used for precision; they matter for the local integrator
  (`ComponentsMarkov.lean` instantiates `numer`, `den` by the fixed-arity procedure).
* Explicit constant `4δ/Q` (the paper's (Tape 3) bound `2δ/Q` needs `|Ñ| ≤ Q̃`, which the
  separately computed numerator and denominator need not satisfy; clipping recovers the bound
  up to the factor `2`).
* The exterior variant (a subtree omitted, its entry prescribed by unary launch tests) is not
  formalized separately; it is the same recursion on the tree with that subtree removed and the
  launch tests included in `obs` (the masses are then those of a subprobability law).
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

/-! ### Clipping to the closed unit disk -/

section Clip

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Radial projection onto the closed unit disk. -/
noncomputable def clip (z : 𝕜) : 𝕜 := if ‖z‖ ≤ 1 then z else ((‖z‖⁻¹ : ℝ) : 𝕜) * z

theorem norm_clip_le (z : 𝕜) : ‖clip z‖ ≤ 1 := by
  unfold clip
  split_ifs with h
  · exact h
  · push Not at h
    have h0 : 0 < ‖z‖ := by linarith
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']

/-- **Clipping is non-expansive towards the unit disk.** -/
theorem norm_clip_sub_le (z w : 𝕜) (hw : ‖w‖ ≤ 1) : ‖clip z - w‖ ≤ ‖z - w‖ := by
  unfold clip
  split_ifs with h
  · exact le_rfl
  · push Not at h
    set ρ := ‖z‖ with hρ
    have hρ0 : 0 < ρ := by linarith
    have htle : RCLike.re (inner 𝕜 z w) ≤ ρ :=
      (re_inner_le_norm z w).trans (by nlinarith [norm_nonneg w])
    have hA := norm_sub_sq (𝕜 := 𝕜) (((ρ⁻¹ : ℝ) : 𝕜) * z) w
    have hB := norm_sub_sq (𝕜 := 𝕜) z w
    have hre : RCLike.re (inner 𝕜 (((ρ⁻¹ : ℝ) : 𝕜) * z) w) = ρ⁻¹ * RCLike.re (inner 𝕜 z w) := by
      rw [← smul_eq_mul, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    have hn : ‖((ρ⁻¹ : ℝ) : 𝕜) * z‖ = 1 := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hρ0), ← hρ, inv_mul_cancel₀ hρ0.ne']
    rw [hre, hn] at hA
    have key : ‖((ρ⁻¹ : ℝ) : 𝕜) * z - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [hA, hB, ← hρ]
      set t := RCLike.re (inner 𝕜 z w)
      set s := ρ⁻¹ * t with hs
      have hts : t = ρ * s := by rw [hs, ← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul]
      have hs1 : s ≤ 1 := by
        rw [hs]
        calc ρ⁻¹ * t ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left htle (inv_nonneg.2 hρ0.le)
          _ = 1 := inv_mul_cancel₀ hρ0.ne'
      rw [hts]
      have h1 : s * (ρ - 1) ≤ 1 * (ρ - 1) := mul_le_mul_of_nonneg_right hs1 (by linarith)
      nlinarith [sq_nonneg (ρ - 1)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

/-- **Division by the local normalization, then clipping.** If `Q > 0`, `|Q̃ − Q| ≤ δ`,
`‖Ñ − N‖ ≤ δ` and `‖N‖ ≤ Q`, then `‖clip(Ñ/Q̃) − N/Q‖ ≤ 4δ/Q`. -/
theorem clip_ratio_le {Q Q' δ : ℝ} {N N' : 𝕜} (hQ : 0 < Q) (hQQ : |Q' - Q| ≤ δ)
    (hNN : ‖N' - N‖ ≤ δ) (hN : ‖N‖ ≤ Q) :
    ‖clip (N' / (Q' : 𝕜)) - N / (Q : 𝕜)‖ ≤ 4 * δ / Q := by
  have hQne : (Q : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hQ.ne'
  have hw : ‖N / (Q : 𝕜)‖ ≤ 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hQ]
    exact (div_le_one hQ).2 hN
  by_cases hδ : 2 * δ ≤ Q
  · have hQ' : Q / 2 ≤ Q' := by
      have := (abs_le.1 hQQ).1; linarith
    have hQ'pos : 0 < Q' := by linarith
    have h := norm_div_sub_div_le (𝕜 := 𝕜) hQ'pos hQQ hNN hN
    refine (norm_clip_sub_le _ _ hw).trans (h.trans ?_)
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hQQ
    rw [div_le_div_iff₀ hQ'pos hQ]
    nlinarith
  · push Not at hδ
    calc ‖clip (N' / (Q' : 𝕜)) - N / (Q : 𝕜)‖ ≤ ‖clip (N' / (Q' : 𝕜))‖ + ‖N / (Q : 𝕜)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_clip_le _) hw
      _ ≤ 4 * δ / Q := by rw [le_div_iff₀ hQ]; linarith

end Clip

/-! ### Products on the unit disk -/

/-- `‖∏ a − ∏ b‖ ≤ ∑ ‖a_i − b_i‖` when all factors lie in the closed unit disk. -/
theorem norm_prod_sub_prod_le {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (a b : ι → 𝕜)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hbs : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have haj := ha j (Finset.mem_insert_self j s)
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

/-! ### The component tree -/

/-- Lifting a table of child values to the launch label (`none` = inactive gives `1`). -/
def liftV {X 𝕜 : Type*} [One 𝕜] (v : X → 𝕜) : Option X → 𝕜
  | none => 1
  | some x => v x

theorem norm_liftV_le {X 𝕜 : Type*} [RCLike 𝕜] (v : X → 𝕜) (hv : ∀ x, ‖v x‖ ≤ 1)
    (o : Option X) : ‖liftV v o‖ ≤ 1 := by
  cases o with
  | none => simp [liftV]
  | some x => exact hv x

/-- A rooted tree (forest) of locally normalized component tapes. -/
structure CompTapes (C : ℕ) (X Ω 𝕜 : Type*) [Fintype Ω] [RCLike 𝕜] where
  /-- the parent component (`none` at a root) -/
  par : Fin C → Option (Fin C)
  par_lt : ∀ a p, par a = some p → p < a
  /-- raw law of the tape of component `a` given entry `x` -/
  P : Fin C → X → Ω → ℝ
  P_nonneg : ∀ a x ω, 0 ≤ P a x ω
  /-- local acceptance -/
  h : Fin C → X → Ω → ℝ
  h_nonneg : ∀ a x ω, 0 ≤ h a x ω
  h_le_one : ∀ a x ω, h a x ω ≤ 1
  /-- positive acceptance mass `Q a x = E_P h` -/
  Q_pos : ∀ a x, 0 < ∑ ω, P a x ω * h a x ω
  /-- the product of the unary observations of the component -/
  obs : Fin C → X → Ω → 𝕜
  obs_le : ∀ a x ω, ‖obs a x ω‖ ≤ 1
  /-- the launch label of component `c`, read from the tape of its parent -/
  ent : Fin C → Ω → Option X

namespace CompTapes

open CriticalCounting.Integration.Tapes

variable {C : ℕ} {X Ω 𝕜 : Type*} [Fintype Ω] [RCLike 𝕜] (D : CompTapes C X Ω 𝕜)

/-- The component tree as a (trivial) Markov forest, to reuse the tree combinatorics. -/
def forest : MarkovForest C Unit where
  par := D.par
  par_lt := D.par_lt
  κ := fun _ _ _ => 1
  κ_nonneg := fun _ _ _ => zero_le_one
  κ_sum := fun _ _ => by simp

/-- The children of a component. -/
def children (a : Fin C) : Finset (Fin C) := D.forest.children a

theorem mem_children {a c : Fin C} : c ∈ D.children a ↔ D.par c = some a :=
  D.forest.mem_children

theorem lt_of_mem_children {a c : Fin C} (h : c ∈ D.children a) : a.val < c.val :=
  D.par_lt c a ((D.mem_children).1 h)

/-- Unnormalized weight `P h`. -/
def wt (a : Fin C) (x : X) (ω : Ω) : ℝ := D.P a x ω * D.h a x ω

/-- The local normalization `Q_a^x = E_P h`. -/
def Q (a : Fin C) (x : X) : ℝ := ∑ ω, D.wt a x ω

/-- The normalized law `ν_a^x = h P / Q`. -/
noncomputable def nw (a : Fin C) (x : X) (ω : Ω) : ℝ := D.wt a x ω / D.Q a x

/-- Expectation under the normalized law `ν_a^x`. -/
noncomputable def nE (a : Fin C) (x : X) (f : Ω → ℝ) : ℝ := ∑ ω, D.nw a x ω * f ω

theorem wt_nonneg (a : Fin C) (x : X) (ω : Ω) : 0 ≤ D.wt a x ω :=
  mul_nonneg (D.P_nonneg a x ω) (D.h_nonneg a x ω)

theorem Q_pos' (a : Fin C) (x : X) : 0 < D.Q a x := D.Q_pos a x

theorem nw_nonneg (a : Fin C) (x : X) (ω : Ω) : 0 ≤ D.nw a x ω :=
  div_nonneg (D.wt_nonneg a x ω) (D.Q_pos' a x).le

theorem sum_nw (a : Fin C) (x : X) : ∑ ω, D.nw a x ω = 1 := by
  unfold nw
  rw [← Finset.sum_div]
  exact div_self (D.Q_pos' a x).ne'

theorem nE_nonneg (a : Fin C) (x : X) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ D.nE a x f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (D.nw_nonneg a x ω) (hf ω)

theorem nE_le_one (a : Fin C) (x : X) {f : Ω → ℝ} (hf : ∀ ω, f ω ≤ 1) : D.nE a x f ≤ 1 := by
  calc D.nE a x f ≤ ∑ ω, D.nw a x ω * 1 :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hf ω) (D.nw_nonneg a x ω)
    _ = 1 := by simp [D.sum_nw]

/-- **The true conditional expectation** of the product of the observations in the subtree of
`a`, given entry `x` at `a`. -/
noncomputable def trueV (a : Fin C) (x : X) : 𝕜 :=
  ∑ ω, ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω *
    ∏ c ∈ (D.children a).attach, liftV (fun x' => trueV c.1 x') (D.ent c.1 ω)
termination_by C - a.val
decreasing_by
  have h1 := D.lt_of_mem_children c.2
  have := c.1.isLt
  omega

theorem trueV_eq (a : Fin C) (x : X) :
    D.trueV a x = ∑ ω, ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω *
      ∏ c ∈ D.children a, liftV (D.trueV c) (D.ent c ω) := by
  rw [trueV]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  exact Finset.prod_attach (D.children a) (fun c => liftV (D.trueV c) (D.ent c ω))

/-- A normalized average of products of unit-disk values lies in the unit disk. -/
theorem norm_avg_le (a : Fin C) (x : X) (g : Ω → 𝕜) (hg : ∀ ω, ‖g ω‖ ≤ 1) :
    ‖∑ ω, ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * g ω‖ ≤ 1 := by
  calc ‖∑ ω, ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * g ω‖
      ≤ ∑ ω, ‖((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * g ω‖ := norm_sum_le _ _
    _ ≤ ∑ ω, D.nw a x ω := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.nw_nonneg a x ω)]
        calc D.nw a x ω * ‖D.obs a x ω‖ * ‖g ω‖ ≤ D.nw a x ω * 1 * 1 := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (D.obs_le a x ω) (hg ω) (norm_nonneg _) zero_le_one)
                (D.nw_nonneg a x ω)
          _ = D.nw a x ω := by ring
    _ = 1 := D.sum_nw a x

theorem norm_trueV_le (a : Fin C) (x : X) : ‖D.trueV a x‖ ≤ 1 := by
  rw [D.trueV_eq]
  refine D.norm_avg_le a x _ fun ω => ?_
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun c hc => ?_
  have hlt := D.lt_of_mem_children hc
  exact norm_liftV_le _ (fun x' => norm_trueV_le c x') _
termination_by C - a.val
decreasing_by
  have := c.isLt
  omega

/-! ### The bottom-up oracle -/

/-- **The unary bottom-up oracle.** `numer a x v` is the local integrator for the raw numerator
`E_P[h · obs · ∏_c lift(v_c)(ent c)]` with a table `v` of child values (only the children of `a`
are filled in), `den a x` the one for `Q_a^x`; the value is clipped to the unit disk. -/
noncomputable def orc (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (a : Fin C) (x : X) : 𝕜 :=
  clip (numer a x (fun c x' => if _h : c ∈ D.children a then orc numer den c x' else 0) /
    ((den a x : ℝ) : 𝕜))
termination_by C - a.val
decreasing_by
  have := c.isLt
  have := D.lt_of_mem_children _h
  omega

/-- The child table used at component `a`. -/
noncomputable def tbl (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (a : Fin C) : Fin C → X → 𝕜 :=
  fun c x' => if c ∈ D.children a then D.orc numer den c x' else 0

theorem orc_eq (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (a : Fin C) (x : X) :
    D.orc numer den a x = clip (numer a x (D.tbl numer den a) / ((den a x : ℝ) : 𝕜)) := by
  rw [orc]
  simp only [dite_eq_ite]
  rfl

theorem norm_orc_le (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (a : Fin C) (x : X) : ‖D.orc numer den a x‖ ≤ 1 := by
  rw [orc_eq]; exact norm_clip_le _

theorem norm_tbl_le (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (a c : Fin C) (x' : X) : ‖D.tbl numer den a c x'‖ ≤ 1 := by
  unfold tbl
  split_ifs
  · exact D.norm_orc_le numer den c x'
  · simp

/-- **Accuracy of the local integrators** with tolerance `δ a x`: the denominator is within
`δ` of `Q_a^x`, and for every child table in the unit disk the numerator is within `δ` of the
raw integral `E_P[h · obs · ∏_{c child} lift(v_c)(ent c)]`. -/
def LocalAccurate (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (δ : Fin C → X → ℝ) : Prop :=
  (∀ a x, |den a x - D.Q a x| ≤ δ a x) ∧
  ∀ a x (v : Fin C → X → 𝕜), (∀ c x', ‖v c x'‖ ≤ 1) →
    ‖numer a x v - ∑ ω, ((D.wt a x ω : ℝ) : 𝕜) * D.obs a x ω *
      ∏ c ∈ D.children a, liftV (v c) (D.ent c ω)‖ ≤ δ a x

/-- The error of the oracle at a launch label (`0` if inactive). -/
noncomputable def liftErr (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (c : Fin C) (o : Option X) : ℝ :=
  ‖liftV (D.orc numer den c) o - liftV (D.trueV c) o‖

/-- **One component: child errors add, local division only on the local error.** -/
theorem orc_local_error (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (δ : Fin C → X → ℝ) (hacc : D.LocalAccurate numer den δ) (a : Fin C) (x : X) :
    ‖D.orc numer den a x - D.trueV a x‖ ≤
      4 * δ a x / D.Q a x +
        D.nE a x (fun ω => ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω)) := by
  have hQ := D.Q_pos' a x
  have hQne : ((D.Q a x : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hQ.ne'
  -- the exact numerator with the oracle's child values
  set Po : Ω → 𝕜 := fun ω => ∏ c ∈ D.children a, liftV (D.orc numer den c) (D.ent c ω) with hPo
  set Pt : Ω → 𝕜 := fun ω => ∏ c ∈ D.children a, liftV (D.trueV c) (D.ent c ω) with hPt
  set Nst : 𝕜 := ∑ ω, ((D.wt a x ω : ℝ) : 𝕜) * D.obs a x ω * Po ω with hNst
  have hPo1 : ∀ ω, ‖Po ω‖ ≤ 1 := fun ω => by
    rw [hPo, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
      (fun c _ => norm_liftV_le _ (D.norm_orc_le numer den c) _)
  have hNnum : ‖numer a x (D.tbl numer den a) - Nst‖ ≤ δ a x := by
    have h := hacc.2 a x (D.tbl numer den a) (D.norm_tbl_le numer den a)
    have e : ∀ ω, ∏ c ∈ D.children a, liftV (D.tbl numer den a c) (D.ent c ω) = Po ω := by
      intro ω
      refine Finset.prod_congr rfl fun c hc => ?_
      have : D.tbl numer den a c = D.orc numer den c := by
        funext x'; unfold tbl; exact if_pos hc
      rw [this]
    simp only [e] at h
    exact h
  have hNle : ‖Nst‖ ≤ D.Q a x := by
    calc ‖Nst‖ ≤ ∑ ω, ‖((D.wt a x ω : ℝ) : 𝕜) * D.obs a x ω * Po ω‖ := norm_sum_le _ _
      _ ≤ ∑ ω, D.wt a x ω := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.wt_nonneg a x ω)]
          calc D.wt a x ω * ‖D.obs a x ω‖ * ‖Po ω‖ ≤ D.wt a x ω * 1 * 1 := by
                rw [mul_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (D.obs_le a x ω) (hPo1 ω) (norm_nonneg _) zero_le_one)
                  (D.wt_nonneg a x ω)
            _ = D.wt a x ω := by ring
      _ = D.Q a x := rfl
  have h1 : ‖D.orc numer den a x - Nst / ((D.Q a x : ℝ) : 𝕜)‖ ≤ 4 * δ a x / D.Q a x := by
    rw [orc_eq]
    exact clip_ratio_le hQ (hacc.1 a x) hNnum hNle
  have hNQ : Nst / ((D.Q a x : ℝ) : 𝕜) = ∑ ω, ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * Po ω := by
    rw [hNst, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [nw, RCLike.ofReal_div]
    field_simp
  have h2 : ‖Nst / ((D.Q a x : ℝ) : 𝕜) - D.trueV a x‖ ≤
      D.nE a x (fun ω => ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω)) := by
    rw [hNQ, D.trueV_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun ω _ => ?_
    have e : ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * Po ω -
        ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * Pt ω =
        ((D.nw a x ω : ℝ) : 𝕜) * D.obs a x ω * (Po ω - Pt ω) := by ring
    rw [e, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.nw_nonneg a x ω)]
    have hp := norm_prod_sub_prod_le (D.children a)
      (fun c => liftV (D.orc numer den c) (D.ent c ω)) (fun c => liftV (D.trueV c) (D.ent c ω))
      (fun c _ => norm_liftV_le _ (D.norm_orc_le numer den c) _)
      (fun c _ => norm_liftV_le _ (D.norm_trueV_le c) _)
    calc D.nw a x ω * ‖D.obs a x ω‖ * ‖Po ω - Pt ω‖ ≤ D.nw a x ω * 1 *
          ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (D.obs_le a x ω) hp (norm_nonneg _) zero_le_one) (D.nw_nonneg a x ω)
      _ = D.nw a x ω * ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω) := by ring
  calc ‖D.orc numer den a x - D.trueV a x‖
      ≤ ‖D.orc numer den a x - Nst / ((D.Q a x : ℝ) : 𝕜)‖ +
        ‖Nst / ((D.Q a x : ℝ) : 𝕜) - D.trueV a x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### Activation probabilities and the total error -/

variable [Fintype X] [DecidableEq X]

/-- The probability that component `a` is launched with entry `x`, under the true law with root
entry laws `π`. -/
noncomputable def act (π : Fin C → X → ℝ) (a : Fin C) (x : X) : ℝ :=
  match _hp : D.par a with
  | none => π a x
  | some p => ∑ xp, act π p xp * D.nE p xp (fun ω => if D.ent a ω = some x then 1 else 0)
termination_by a.val
decreasing_by exact D.par_lt a p _hp

theorem act_root (π : Fin C → X → ℝ) {a : Fin C} (hp : D.par a = none) (x : X) :
    D.act π a x = π a x := by
  rw [act]
  split
  · rfl
  · next p hp' => rw [hp] at hp'; cases hp'

theorem act_child (π : Fin C → X → ℝ) {a p : Fin C} (hp : D.par a = some p) (x : X) :
    D.act π a x =
      ∑ xp, D.act π p xp * D.nE p xp (fun ω => if D.ent a ω = some x then 1 else 0) := by
  rw [act]
  split
  · next hp' => rw [hp] at hp'; cases hp'
  · next p' hp' => rw [hp] at hp'; cases hp'; rfl

theorem act_nonneg (π : Fin C → X → ℝ) (hπ : ∀ a x, 0 ≤ π a x) (a : Fin C) (x : X) :
    0 ≤ D.act π a x := by
  cases hp : D.par a with
  | none => rw [D.act_root π hp]; exact hπ a x
  | some p =>
    have := D.par_lt a p hp
    rw [D.act_child π hp]
    exact Finset.sum_nonneg fun xp _ => mul_nonneg (act_nonneg π hπ p xp)
      (D.nE_nonneg p xp fun ω => by split_ifs <;> norm_num)
termination_by a.val

/-- The weighted error of component `a`. -/
noncomputable def errS (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (π : Fin C → X → ℝ) (a : Fin C) : ℝ :=
  ∑ x, D.act π a x * ‖D.orc numer den a x - D.trueV a x‖

/-- The weighted local error budget of component `b`. -/
noncomputable def locL (δ : Fin C → X → ℝ) (π : Fin C → X → ℝ) (b : Fin C) : ℝ :=
  ∑ x, D.act π b x * (4 * δ b x / D.Q b x)

theorem liftErr_eq_sum (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (c : Fin C) (o : Option X) :
    D.liftErr numer den c o =
      ∑ x', (if o = some x' then 1 else 0) * ‖D.orc numer den c x' - D.trueV c x'‖ := by
  cases o with
  | none => simp [liftErr, liftV]
  | some x0 =>
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq univ x0]
    simp [liftErr, liftV]

/-- The weighted child errors reassemble into the children's weighted errors. -/
theorem sum_act_nE_liftErr (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (π : Fin C → X → ℝ) {a c : Fin C} (hc : c ∈ D.children a) :
    ∑ x, D.act π a x * D.nE a x (fun ω => D.liftErr numer den c (D.ent c ω)) =
      D.errS numer den π c := by
  have hp : D.par c = some a := (D.mem_children).1 hc
  unfold errS
  simp only [D.act_child π hp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [D.liftErr_eq_sum, nE, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- **The local step, weighted by the activation law.** -/
theorem errS_le (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (δ : Fin C → X → ℝ) (hacc : D.LocalAccurate numer den δ) (π : Fin C → X → ℝ)
    (hπ : ∀ a x, 0 ≤ π a x) (a : Fin C) :
    D.errS numer den π a ≤ D.locL δ π a + ∑ c ∈ D.children a, D.errS numer den π c := by
  have h1 : D.errS numer den π a ≤ ∑ x, D.act π a x * (4 * δ a x / D.Q a x +
      D.nE a x (fun ω => ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω))) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (D.orc_local_error numer den δ hacc a x) (D.act_nonneg π hπ a x)
  refine h1.trans (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  have e : ∀ x, D.nE a x (fun ω => ∑ c ∈ D.children a, D.liftErr numer den c (D.ent c ω)) =
      ∑ c ∈ D.children a, D.nE a x (fun ω => D.liftErr numer den c (D.ent c ω)) := by
    intro x
    simp only [nE, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← D.sum_act_nE_liftErr numer den π hc]

/-- **Errors add over the components.** The `π`-weighted error at the roots is at most the sum,
over all components `b` and entries `x`, of the activation probability times the local
error `4 δ_b^x / Q_b^x`. -/
theorem orc_total_error (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (δ : Fin C → X → ℝ) (hacc : D.LocalAccurate numer den δ) (π : Fin C → X → ℝ)
    (hπ : ∀ a x, 0 ≤ π a x) :
    ∑ a ∈ univ.filter (fun a : Fin C => D.par a = none), ∑ x,
        π a x * ‖D.orc numer den a x - D.trueV a x‖ ≤
      ∑ b, ∑ x, D.act π b x * (4 * δ b x / D.Q b x) := by
  set F := D.forest with hF
  -- the potential at stage `t`
  set Φ : ℕ → ℝ := fun t => ∑ b ∈ univ.filter (fun b : Fin C => b.val < t), D.locL δ π b +
    ∑ u ∈ F.front t, D.errS numer den π u with hΦ
  have hstep : ∀ t : Fin C, Φ t.val ≤ Φ (t.val + 1) := by
    intro t
    simp only [hΦ]
    rw [F.front_eq_insert t, Finset.sum_insert (F.not_mem_front' t), MarkovForest.filter_lt_succ t,
      Finset.sum_insert (by simp), F.front_succ t,
      Finset.sum_union (F.disjoint_front'_children t)]
    have := D.errS_le numer den δ hacc π hπ t
    have hch : F.children t = D.children t := rfl
    rw [hch]
    linarith
  have hmono : ∀ k, k ≤ C → Φ 0 ≤ Φ k := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep ⟨k, by omega⟩)
  have h0 : Φ 0 = ∑ a ∈ univ.filter (fun a : Fin C => D.par a = none), ∑ x,
      π a x * ‖D.orc numer den a x - D.trueV a x‖ := by
    simp only [hΦ, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
    rw [F.front_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hp : D.par a = none := (Finset.mem_filter.1 ha).2
    simp only [errS, D.act_root π hp]
  have hC : Φ C = ∑ b, ∑ x, D.act π b x * (4 * δ b x / D.Q b x) := by
    simp only [hΦ, F.front_N, Finset.sum_empty, add_zero]
    have : univ.filter (fun b : Fin C => b.val < C) = univ := by
      ext b; simp
    rw [this]
    rfl
  rw [← h0, ← hC]
  exact hmono C le_rfl

/-- The activation law of every component has mass at most one. -/
theorem sum_act_le_one (π : Fin C → X → ℝ) (hπ : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x ≤ 1) (a : Fin C) : ∑ x, D.act π a x ≤ 1 := by
  cases hp : D.par a with
  | none => simp only [D.act_root π hp]; exact hπ1 a hp
  | some p =>
    have := D.par_lt a p hp
    have ih := sum_act_le_one π hπ hπ1 p
    simp only [D.act_child π hp]
    rw [Finset.sum_comm]
    calc ∑ xp, ∑ x, D.act π p xp * D.nE p xp (fun ω => if D.ent a ω = some x then 1 else 0)
        = ∑ xp, D.act π p xp * D.nE p xp
            (fun ω => ∑ x, if D.ent a ω = some x then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun xp _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [nE, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ xp, D.act π p xp * 1 := by
          refine Finset.sum_le_sum fun xp _ => mul_le_mul_of_nonneg_left
            (D.nE_le_one p xp fun ω => ?_) (D.act_nonneg π hπ p xp)
          cases D.ent a ω with
          | none => simp
          | some x0 => simp
      _ ≤ 1 := by simpa using ih
termination_by a.val

/-- **No product of local normalization floors.** With relative local tolerances
`δ_b^x ≤ η · Q_b^x` and root entry laws of mass `≤ 1`, the total error is at most `4 C η`,
`C` the number of components. -/
theorem orc_total_error_rel (numer : Fin C → X → (Fin C → X → 𝕜) → 𝕜) (den : Fin C → X → ℝ)
    (δ : Fin C → X → ℝ) (hacc : D.LocalAccurate numer den δ) {η : ℝ} (hη : 0 ≤ η)
    (hδ : ∀ b x, δ b x ≤ η * D.Q b x) (π : Fin C → X → ℝ) (hπ : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x ≤ 1) :
    ∑ a ∈ univ.filter (fun a : Fin C => D.par a = none), ∑ x,
        π a x * ‖D.orc numer den a x - D.trueV a x‖ ≤ 4 * C * η := by
  refine (D.orc_total_error numer den δ hacc π hπ).trans ?_
  calc ∑ b, ∑ x, D.act π b x * (4 * δ b x / D.Q b x)
      ≤ ∑ b : Fin C, ∑ x, D.act π b x * (4 * η) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (D.act_nonneg π hπ b x)
        rw [div_le_iff₀ (D.Q_pos' b x)]
        nlinarith [hδ b x, D.Q_pos' b x]
    _ = ∑ b : Fin C, (4 * η) * ∑ x, D.act π b x := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ _b : Fin C, (4 * η) * 1 := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (D.sum_act_le_one π hπ hπ1 b) (by positivity)
    _ = 4 * C * η := by simp; ring

end CompTapes

end CriticalCounting.Integration.TapesGeneral
