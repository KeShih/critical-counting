import CritFPTAS.ScaleLocal
import CritFPTAS.GramSDP
import CritFPTAS.Main

/-!
# Deterministic integration, part 0: shared vocabulary (the contact ball and the live norms)

Sources: `proof/integration.md` (all), `proof/algorithm.md` §§2, 4.  Design report:
`formalization/reports/HYPFIT-design.md` (this batch).

This file fixes the vocabulary used by every node of the HYP-FIT / deterministic-integration DAG.

## The contact ball and gauge (algorithm.md §2) — a genuine LOCAL contraction product

A **public table** at a departure is a fixed bounded number of independent trials; a trial draws a
tuple by a rational law and reports past move types at fixed-radius addresses, giving an enlarged
letter `α = (raw letter, tuple, answers)`.  One operator-norm-`≤ 1` matrix reads the trials; the
value at a live history is the **draw-average** of `⟨u, M(α₁)⋯M(α_t) v⟩` with `‖u‖, ‖v‖ ≤ 1`.

We model this **faithfully as a local contraction product** (`IsContactReading`): a finite enlarged
alphabet `α : Type` (`Fintype`), a finite-dimensional real inner-product space `E`, unit endpoints
`u, v`, read matrices `M : BallView d r → Letter d → α → (E →L[ℝ] E)` of operator norm `≤ 1`, and a
sub-probability draw law `law : BallView d r → Letter d → α → ℝ` — **both indexed by the radius-`r`
view `BallView d r` (ScaleLocal) and the raw letter, i.e. determined by fixed-radius data of the
problem `P`**.  For independent per-step draws the draw-average collapses to the product of the
averaged contractions `∑_a law(view,ℓ,a) • M(view,ℓ,a)` (each a contraction), evaluated along the
history: `localAgg`/`localStep`.  The value is `⟨v, localAgg … t w⟩`.

Why this is **not vacuous** (round-2 repair; see the report).  Because the matrices/law are indexed
by the *finite* `BallView d r` — one shared table across all graphs — a contact reading is **not**
an arbitrary bounded function: its value couples all histories through a fixed finite set of local
operators, so a generic bounded function (e.g. a truncated `exactA`) is **not** in a small gauge
ball.  (Had a reading been "any function with `|·| ≤ 1`", the gauge ball would collapse to the
sup-norm ball and `APPROX-HYP` would follow by truncation — the defect this rewrite fixes.)
`IsContactReading.abs_le` records the one direction that does hold: the ball lies inside the
sup-norm ball of the same radius.

The **deep** content of a reading (readout/packets/`(B25)`/`(V8)`/spin core) is still not
unfolded: it enters only through the single stated-sorry `APPROX-HYP` (`approx_hyp`), whose force is
exactly that `UA` lies in the *local* gauge ball of radius `e^{O(L)}`.

A function has **gauge at most `N`** (`InGauge P N f`) if it is a finite mixture of contact readings
with sum of absolute weights `≤ N` ("mixtures with sum of absolute weights at most `N` also have
gauge at most `N`", algorithm.md §2).

## Live norms

The live `L²(μ_t)` norm of a prediction is `DeletionTree.levelNormSq` (Main/Histories).  The "live
second norm" of integration §5 and the prefix `L²` of §§1–4 are this norm at level `t`; the
full fitting norm is the sum over `t < N` (`DeletionTree.loss` already uses the same measures).
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-! ## The scale parameter `L = log((2n+2)/s)` (algorithm.md §2) -/

/-- `L(n, s) = log((2n+2)/s)`, the scale parameter of the public tables (algorithm.md §2:
`L = log((2n+2)/s)`, `s ∈ (0, 1/2)`). -/
noncomputable def scaleL (n : ℕ) (s : ℝ) : ℝ := Real.log ((2 * (n : ℝ) + 2) / s)

/-- A gauge of the form `e^{O_d(L)}`: `exp (C · scaleL n s)` for a degree constant `C`. -/
noncomputable def gaugeExp (C : ℝ) (n : ℕ) (s : ℝ) : ℝ := Real.exp (C * scaleL n s)

/-! ## The local contraction product (the contact ball) -/

section Contact

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- One step of a radius-`r` local contraction product: the averaged contraction read off the
radius-`r` view at a live history (the identity on dead histories, matching "`1` on dead moves"). -/
noncomputable def localStep (P : DirectedProblem V d) (r : ℕ) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : BallView d r → Letter d → α → E →L[ℝ] E) (law : BallView d r → Letter d → α → ℝ)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) : E →L[ℝ] E :=
  match P.run w with
  | some st => ∑ a, law (P.ballView r st) ℓ a • M (P.ballView r st) ℓ a
  | none => ContinuousLinearMap.id ℝ E

/-- The aggregate vector `M(α along w) u` of a radius-`r` local contraction product. -/
noncomputable def localAgg (P : DirectedProblem V d) (r : ℕ) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
    (M : BallView d r → Letter d → α → E →L[ℝ] E) (law : BallView d r → Letter d → α → ℝ) :
    (t : ℕ) → Word d t → E
  | 0, _ => u
  | t + 1, w => localStep P r M law (Fin.tail w) (w 0) (localAgg P r u M law t (Fin.tail w))

/-- `f` is a **contact reading**: the value of one radius-`r` local contraction product with finite
enlarged alphabet `α`, finite-dimensional `E`, unit endpoints and contraction read matrices, with a
sub-probability draw law — all indexed by the fixed-radius view `BallView d r` and the raw letter. -/
def IsContactReading (P : DirectedProblem V d) (g : Fn d) : Prop :=
  ∃ (r : ℕ) (α E : Type) (_ : Fintype α) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (u v : E) (M : BallView d r → Letter d → α → E →L[ℝ] E) (law : BallView d r → Letter d → α → ℝ),
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ view ℓ a, ‖M view ℓ a‖ ≤ 1) ∧
    (∀ view ℓ, (∀ a, 0 ≤ law view ℓ a) ∧ ∑ a, law view ℓ a ≤ 1) ∧
    ∀ t (w : Word d t), g t w = ⟪v, localAgg P r u M law t w⟫

/-- `f` has **gauge at most `N`**: a finite mixture of contact readings with absolute weights
summing to `≤ N`. -/
def InGauge (P : DirectedProblem V d) (N : ℝ) (f : Fn d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → Fn d),
    (∑ i, |c i| ≤ N) ∧ (∀ i, IsContactReading P (g i)) ∧ ∀ t (w : Word d t), f t w = ∑ i, c i * g i t w

/-- A local step is a contraction (the averaged contraction has operator norm `≤ 1`; the identity
`≤ 1`). -/
theorem localStep_norm_le (P : DirectedProblem V d) (r : ℕ) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : BallView d r → Letter d → α → E →L[ℝ] E}
    {law : BallView d r → Letter d → α → ℝ}
    (hM : ∀ view ℓ a, ‖M view ℓ a‖ ≤ 1)
    (hlaw : ∀ view ℓ, (∀ a, 0 ≤ law view ℓ a) ∧ ∑ a, law view ℓ a ≤ 1)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) : ‖localStep P r M law w ℓ‖ ≤ 1 := by
  unfold localStep
  split
  · rename_i st _
    calc ‖∑ a, law (P.ballView r st) ℓ a • M (P.ballView r st) ℓ a‖
        ≤ ∑ a, ‖law (P.ballView r st) ℓ a • M (P.ballView r st) ℓ a‖ := norm_sum_le _ _
      _ = ∑ a, law (P.ballView r st) ℓ a * ‖M (P.ballView r st) ℓ a‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hlaw _ ℓ).1 a)]
      _ ≤ ∑ a, law (P.ballView r st) ℓ a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hM _ ℓ a) ((hlaw _ ℓ).1 a)
      _ = ∑ a, law (P.ballView r st) ℓ a := by simp
      _ ≤ 1 := (hlaw _ ℓ).2
  · exact ContinuousLinearMap.norm_id_le

/-- The aggregate vector has norm `≤ ‖u‖ ≤ 1`. -/
theorem localAgg_norm_le (P : DirectedProblem V d) (r : ℕ) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E}
    {M : BallView d r → Letter d → α → E →L[ℝ] E} {law : BallView d r → Letter d → α → ℝ}
    (hM : ∀ view ℓ a, ‖M view ℓ a‖ ≤ 1)
    (hlaw : ∀ view ℓ, (∀ a, 0 ≤ law view ℓ a) ∧ ∑ a, law view ℓ a ≤ 1) :
    ∀ (t : ℕ) (w : Word d t), ‖localAgg P r u M law t w‖ ≤ ‖u‖
  | 0, _ => by simp [localAgg]
  | t + 1, w => by
    rw [localAgg]
    calc ‖localStep P r M law (Fin.tail w) (w 0) (localAgg P r u M law t (Fin.tail w))‖
        ≤ ‖localStep P r M law (Fin.tail w) (w 0)‖ * ‖localAgg P r u M law t (Fin.tail w)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u‖ := by
          refine mul_le_mul (localStep_norm_le P r hM hlaw _ _) (localAgg_norm_le P r hM hlaw t _)
            (norm_nonneg _) (by norm_num)
      _ = ‖u‖ := one_mul _

/-- A contact reading has values in `[-1, 1]`. -/
theorem IsContactReading.abs_le {P : DirectedProblem V d} {g : Fn d} (h : IsContactReading P g)
    (t : ℕ) (w : Word d t) : |g t w| ≤ 1 := by
  obtain ⟨r, α, E, _, _, _, u, v, M, law, hu, hv, hM, hlaw, hg⟩ := h
  rw [hg]
  calc |⟪v, localAgg P r u M law t w⟫| ≤ ‖v‖ * ‖localAgg P r u M law t w‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := by
        refine mul_le_mul hv ((localAgg_norm_le P r hM hlaw t w).trans hu) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- The zero function has gauge `0` (empty mixture). -/
theorem inGauge_zero (P : DirectedProblem V d) : InGauge P 0 (fun _ _ => 0) := by
  refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, ?_, ?_, ?_⟩
  · simp
  · exact fun i => i.elim
  · intro t w; simp

/-- Gauge is monotone in the bound. -/
theorem InGauge.mono {P : DirectedProblem V d} {N N' : ℝ} {f : Fn d}
    (h : InGauge P N f) (hNN : N ≤ N') : InGauge P N' f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc.trans hNN, hg, hf⟩

/-- A single contact reading has gauge `1`. -/
theorem IsContactReading.inGauge_one {P : DirectedProblem V d} {g : Fn d}
    (h : IsContactReading P g) : InGauge P 1 g := by
  refine ⟨PUnit, inferInstance, fun _ => 1, fun _ => g, ?_, fun _ => h, ?_⟩
  · simp
  · intro t w; simp

/-- Gauge-`N` functions are bounded by `N` in modulus at every history (a contact reading is bounded
by `1`): the gauge ball lies inside the sup-norm ball of the same radius.  This is the *only*
inclusion that holds; the reverse fails (the ball is a genuine local-contraction-product restriction,
see the file docstring). -/
theorem InGauge.abs_le {P : DirectedProblem V d} {N : ℝ} {f : Fn d} (h : InGauge P N f)
    (t : ℕ) (w : Word d t) : |f t w| ≤ N := by
  obtain ⟨ι, _, c, g, hc, hg, hf⟩ := h
  rw [hf]
  calc |∑ i, c i * g i t w| ≤ ∑ i, |c i * g i t w| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |g i t w| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |c i| * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hg i).abs_le t w) (abs_nonneg _)
    _ = ∑ i, |c i| := by simp
    _ ≤ N := hc

end Contact

end CritFPTAS
