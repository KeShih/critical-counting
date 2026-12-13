import CriticalCounting.HardCore.Forecast.StageSource
import CriticalCounting.HardCore.D2.Transport

/-!
# D.2: (A1), (A4e), the per-stage fixed-reference trial and (H1b)

Paper (App. D.1, "Lift and trial", and D.2, "Exact factors"):

> Assume, for each sign on every required subtree from its own start,
> `Σ_v P(v)(‖(Ỹ_v − Y_v)u‖² + ‖(J̃_v − J_v)u‖²) ≤ β²‖u‖²` for each fixed input `u`.   (A1)
> ... Put `Δ_j = K̃^i_j − K̃^*_j` on shared rows, zero thereafter. For each fixed target and
> either sign on every remaining subtree,
> `Σ_v P(v) D′_v(u)² ≤ C(aM_δ + e^{−A′L})‖u‖²`, `D′_v(u)² = Σ_j(‖Δ_j u‖² + ‖Δ_j^adj u‖²)`. (H1b)
> Indeed the three charts differ only by fixed masks in `N_I`. From a pre-crossing start the
> probability to hit that set is `O(a)`; afterwards expected further visits are at most
> `CM_δ`. Each lifted mask costs `O(1)`. Apply (A4e) twice to these fixed charts through the
> comparison end, dropping all costs outside that stage only afterwards. The expected stage
> count is bounded by `1 + 1/(1 − Θ)` by conditioning at each subsequent start. The
> exponential term is for artificial endpoints below.

Objects. Everything is stated on the objects of `Forecast/StageCount.lean`,
`StageCost.lean` and `StageSource.lean`: the physical process `child : Z → Fin d → Z` with its
view `view : Z → Slot P` on the uncut physical slot tree (`hstep`), the transport clock, the
piece rows `PieceRow`, the labelled process `tagNext child (rowTag …)`, the clipped per-stage
bill `fixedBill`, the mask sources `maskSource` with the masks `localMask`/`refMask`, the slot
sums `slotSq` and their clipped means `clippedMean`. Lifted operators are not formalized; as in
`StageSource`, the lifted symbols applied to the fixed input `u` are abstract vectors:
`X z j = K̃^i_j u` (actual pair `K̃⁰(y,y′)`), `D z j = K̃⁰(y,y) u` (repeated first tuple),
`R J z j = K̃^*_j u = K̃⁰(z_J,z_J) u` (reference of the retained set `J`), one copy per sign.

Statements (named Props):
* `A1Trial`: (A1) in the abstract raw-trial form of `RawRowTrial` (one chart, one sign).
* `A4eStage`: (A4e) for one comparison from a start, as `Transport.A4eRaw` with the clipped
  row cost `clippedMean`; the boundary term is the expected square `level_n sq`.
* `EndRare`: `E‖Z_end‖² ≤ tol` (beyond some depth the expected boundary square is `≤ tol`);
  the paper's bound is `tol = O(e^{−A′L})‖u‖²`, from (A1) at artificial ends.
* `FixedTrial`: the hypothesis `hfixed` of `StageCost.paid_stage_cost`, verbatim.
* `H1bBound`: (H1b) for one target and both signs, as the raw adaptive bill of the labelled
  process of `paid_stage_cost`.
* `StageComparison`: the data and the two (A4e) comparisons (actual pair vs repeated first
  tuple; repeated first tuple vs reference) of one sign, with their end bounds and the
  latent test bound.

Theorems:
* `A1Trial.mask_le`, `testBound_of_A1`: (A1) gives the per-row `TestBound` used by the mask
  sources (`‖(J̃_z − J_z)u‖ ≤ β‖u‖` and `J_z ∈ [0,1]`).
* `StageComparison.fixedTrial`: the two (A4e) comparisons, their end bounds and the latent
  test give `FixedTrial` with `B = 2d[C_H((1+β)²‖u‖²a + tol₀) + C_H((1+β)²‖u‖²a + tol₁)]`
  (composition of `StageSource.fixed_trial_via_comparisons` with horizon extension).
* `h1b_of_fixedTrial`, `h1b_of_comparisons`: (H1b) for one target, both signs, with
  `tol = (B₊ + B_adj)(1 + (1 − Θ)⁻¹)`, given the cell hypotheses `hc` of `paid_stage_cost`.
* `h1b_of_plan`: on the actual (G5) partition of a `PhysicalCrossing.CrossingPlan`, for every
  piece, the plan's centres, every threshold `a` with `0 < a`, `a⁻¹ ≤ L^m`, every injective port
  numbering and every target, (H1b) holds with `Θ = L^{−r}`, given the two `StageComparison`s
  (the Prop `PlanH1b`).
* `h1b_off_stopped_event`: `PlanH1b` for every prefix of the stopped word, off one bare stopped
  event of probability `≤ e^{−AL}` (composition with `stopped_chart_crossings`).
* `a4eStage_of_backward`: `A4eStage` from backward (T1), (T3) and the row factorization
  (`Transport.a4e_of_backward`); `EndBound.lean` discharges `EndRare` and builds a
  `StageComparison` from the two `A4eStage`s alone (`StageComparison.ofA4e`).

Deviations.
* `M_δ` does not appear: the mask source bound of `StageSource.mask_sources_at_piece` counts
  every visit through the Green sum, so `B` is linear in `a` with no visit factor.
* The two (A4e) inputs are hypotheses (`StageComparison.pair/ref`). `Transport.a4e_of_backward`
  reduces each to backward (T1), (T3) and the pointwise row factorization, which are not
  formalized. `EndRare` is a field here; `EndBound.endRare_window` discharges it from a
  bounded overshoot square (by (A1), `EndBound.sq_le_of_A1`), zero at genuine exhaustion and
  the raw first-moment hypothesis of the additive clock.
* The vectors `X, D, R`, the latent test, the work predicates and the boundary squares are data
  of `StageComparison`; nothing identifies them with the physical lifted symbols (which are not
  defined in Lean). With zero data every hypothesis holds and the conclusion is about zero
  bills; the theorems are informative exactly when the data are the paper's lifted objects.
* (H1b) is the raw adaptive bill of the label process, clipped at the transport cutoff
  `clock ≤ T` (rows beyond are not charged; `tol₀`, `tol₁` bound the expected boundary square of the comparison at the further cutoff `T + Δ`). The paper's `D′_v` sums
  the slot squares at a row; `slotSq` is that unnormalized slot sum, consistent with
  `StageCost`. Restarts with an individual target (zero bill) are as in `paid_stage_cost`.

Review note (adversarial audit, 2026-12-13). Everything proved in the D2 lane is conditional or arithmetic. No physical lifted object is defined: X, D, R, latent, sq, U, Uh, Ur and S are abstract data, and every theorem holds trivially for zero data. Specifically: (A4e) (A4eStage) is an assumption. Transport.a4e_of_backward only proves the absorption algebra from the unproved BackwardRows, T3Absorb, D(m)-shift and row-factorization hypotheses. (H1b) (h1b_of_comparisons, h1b_of_plan, h1b_off_stopped_event) holds for any data satisfying two A4eStage comparisons per sign, EndRare and the latent TestBound, through the proved stage count 1 + 1/(1−Θ). (H1) (h1_of_positive, h1_individual) is geometric-series, Cauchy and floor arithmetic from the unproved Props PositiveSide, HitSplit and hassign. Nothing links them to (H1b), and the Θ in PositiveSide is not tied to the plan's L^{−r}. Per-target bills are not summed over targets. (H2) is stated only; Up is a function of the slot state and is not constrained on dead slots. EndRare is discharged (endRare_window) under the open uniform clock first-moment hypothesis hR and the convention hdead: the comparison square is zero at dead rows before the further cutoff. That is zero padding below genuine exhaustion, not the paper's identity padding. Its compatibility with BackwardRows (the exhaustion-leaf square must be paid by the source) is not checked. The Ledger's floor_combo_* inequalities come from the audit ledger, not the paper text, and endKind is a definition whose lemmas are tautological.
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalCounting.HardCore.D2
open CriticalCounting.ForecastSwap.LiftedPulse CriticalCounting.RawRowTrial
  CriticalCounting.RawRowTrial.Motion CriticalCounting.AngularLoss
  CriticalCounting.HardCore.Geometry

/-! ## (A1) and the latent test -/

section A1
variable {E : Type*} [SeminormedAddCommGroup E] {Z : Type*} {d : ℕ}

/-- (A1), abstract raw-trial form for one chart and one sign and the fixed input `u`:
`pertY v = (Ỹ_v − Y_v)u`, `pertJ v = (J̃_v − J_v)u`, on every subtree from its own start. -/
def A1Trial (child : Z → Fin d → Z) (pertY pertJ : Z → E) (β : ℝ) (u : E) : Prop :=
  ∀ n z, raw child (fun v => ‖pertY v‖ ^ 2 + ‖pertJ v‖ ^ 2) n z ≤ β ^ 2 * ‖u‖ ^ 2

theorem A1Trial.row {child : Z → Fin d → Z} {pertY pertJ : Z → E} {β : ℝ} {u : E}
    (h : A1Trial child pertY pertJ β u) (z : Z) :
    ‖pertY z‖ ^ 2 + ‖pertJ z‖ ^ 2 ≤ β ^ 2 * ‖u‖ ^ 2 :=
  root_bound child (r := fun v => ‖pertY v‖ ^ 2 + ‖pertJ v‖ ^ 2)
    (fun v => by positivity) 0 z (h 1 z)

theorem A1Trial.mask_le {child : Z → Fin d → Z} {pertY pertJ : Z → E} {β : ℝ} {u : E}
    (h : A1Trial child pertY pertJ β u) (hβ : 0 ≤ β) (z : Z) :
    ‖pertJ z‖ ≤ β * ‖u‖ := by
  have h1 := h.row z
  have h2 : ‖pertJ z‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := by nlinarith [sq_nonneg ‖pertY z‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

variable [NormedSpace ℝ E]

/-- (A1) gives the per-row test bound of the mask sources: the latent test is the lift
`J̃_z u = J_z u + (J̃_z − J_z)u` of a numerical vacancy indicator `J_z ∈ [0,1]`. -/
theorem testBound_of_A1 {child : Z → Fin d → Z} {pertY pertJ : Z → E} {β : ℝ} {u : E}
    (h : A1Trial child pertY pertJ β u) (hβ : 0 ≤ β)
    (Jnum : Z → ℝ) (hJ : ∀ z, Jnum z ∈ Set.Icc (0:ℝ) 1) (latent : Z → E)
    (hlat : ∀ z, latent z = Jnum z • u + pertJ z) (z : Z) :
    TestBound u (latent z) β := by
  refine ⟨Jnum z • u, ?_, ?_⟩
  · have he : u - Jnum z • u = (1 - Jnum z) • u := by rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hJ z).2])]
    have := norm_nonneg u
    nlinarith [(hJ z).1]
  · rw [hlat, sub_add_cancel_left, norm_neg]
    exact h.mask_le hβ z

end A1

/-! ## (A4e), end bounds and the fixed-reference trial -/

section Stage
variable {E : Type*} [SeminormedAddCommGroup E] {Z V : Type} {d : ℕ}
  [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (P : PortNumbering G d)

/-- (A4e) for one comparison from the start `z`: the clipped slot mean of the change of a
shared row symbol `X − Y` is paid by the comparison's mask source and its boundary square. -/
def A4eStage (child : Z → Fin d → Z) (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (X Y : Z → Fin d → E) (src sq : Z → ℝ) (CH : ℝ) (z : Z) : Prop :=
  Transport.A4eRaw child sq src (clippedMean P view clock T X Y) CH z

/-- `E‖Z_end‖² ≤ tol`: beyond some depth the expected boundary square is at most `tol`. -/
def EndRare {Z : Type*} (child : Z → Fin d → Z) (sq : Z → ℝ) (tol : ℝ) (z : Z) : Prop :=
  ∃ N0, ∀ n, N0 ≤ n → level child sq n z ≤ tol

/-- The per-stage fixed-reference trial: hypothesis `hfixed` of `paid_stage_cost`. -/
def FixedTrial {I : Finset ℕ} (w : List V) (i : ℕ) (a : ℝ) (child : Z → Fin d → Z)
    (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ) (F : PieceTag I → Z → ℝ) (B : ℝ) : Prop :=
  ∀ (J : PieceTag I) (z : Z) (s : HState V d), (view z).val = some s →
    clock z ≤ T → ToTarget i J.val → i ∈ J.val →
    greenN G d s.x (J.val.biUnion (nbAt G w)) < a →
    ∀ n, raw child (fixedBill P i view clock T F J) n z ≤ B

/-- (H1b) for one target `i` and both signs: the raw adaptive bills of `Δ_j u` (`Fp`) and of
`Δ_j^adj u` (`Fa`) along the labelled restart process, from every start row whose retained
set has no gap below the target. -/
def H1bBound {I : Finset ℕ} (w : List V) (b i : ℕ) (a : ℝ) (c : PieceTag I → V → ℕ)
    (child : Z → Fin d → Z) (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (Fp Fa : PieceTag I → Z → ℝ) (tol : ℝ) : Prop :=
  ∀ (N : ℕ) (y : Z × PieceTag I), ToTarget i y.2.val →
    raw (tagNext child (rowTag P w b i a c view))
        (fun v => fixedBill P i view clock T Fp (rowTag P w b i a c view v) v.1) N y +
    raw (tagNext child (rowTag P w b i a c view))
        (fun v => fixedBill P i view clock T Fa (rowTag P w b i a c view v) v.1) N y ≤ tol

/-- The data of one sign for one target `i`: row symbols on `u`, the latent test, the two
(A4e) comparisons with their sources and boundary squares, and the end bounds. -/
structure StageComparison (child : Z → Fin d → Z) (view : Z → Slot P) (clock : Z → ℝ)
    (T : ℝ) (w : List V) (i : ℕ) (u : E) (common : Z → Finset V) (emit : ℕ → Finset V)
    (L₀ L₁ : Finset V) (β CH tol₀ tol₁ : ℝ) where
  /-- `K̃⁰(y,y′)_j u` (actual pair) at each row and slot. -/
  X : Z → Fin d → E
  /-- `K̃⁰(y,y)_j u` (repeated first tuple). -/
  D : Z → Fin d → E
  /-- `K̃⁰(z_J,z_J)_j u` (reference of the retained set `J`). -/
  R : Finset ℕ → Z → Fin d → E
  work₀ : Z → Prop
  work₁ : Z → Prop
  /-- The lifted latent test `J̃_z u`, common to the three charts. -/
  latent : Z → E
  /-- Boundary squares `‖Z_v‖²` of the two comparisons. -/
  sq₀ : Z → ℝ
  sq₁ : Finset ℕ → Z → ℝ
  test : ∀ t, (work₀ t ∨ work₁ t) → (view t).val ≠ none → TestBound u (latent t) β
  pair : ∀ z, (view z).val ≠ none → clock z ≤ T →
    A4eStage P child view clock T X D
      (maskSource P view work₀ u latent (localMask common emit i L₀)
        (localMask common emit i L₁)) sq₀ CH z ∧ EndRare child sq₀ tol₀ z
  ref : ∀ (J : Finset ℕ) z, ToTarget i J → i ∈ J → (view z).val ≠ none → clock z ≤ T →
    A4eStage P child view clock T D (R J)
      (maskSource P view work₁ u latent (localMask common emit i L₀)
        (fun t => refMask (common t) emit i J)) (sq₁ J) CH z ∧ EndRare child (sq₁ J) tol₁ z

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- (A4e) for one comparison from backward (T1) rows, the (T3) absorption at the start, the
`D(m)` shift and the pointwise factorization of the clipped row change
(`Transport.a4e_of_backward` with `cost = clippedMean`). -/
theorem a4eStage_of_backward {child : Z → Fin d → Z} {view : Z → Slot P} {clock : Z → ℝ}
    {T : ℝ} {X Y : Z → Fin d → E} {sq e2 dZ src mz dm : Z → ℝ} {c C η β' CH : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hη0 : 0 ≤ η) (hη : η * (8 * C) ≤ c)
    (hCH : 0 ≤ CH) (rows : Transport.BackwardRows child sq e2 dZ src mz c C) {z : Z}
    (hT3 : Transport.T3Absorb child sq e2 dZ src η z)
    (hdm : ∀ v, dm v ≤ 2 * dZ v + 2 * β' ^ 2 * mz v)
    (hrow : ∀ v, clippedMean P view clock T X Y v ≤ CH * (e2 v + dm v)) :
    A4eStage P child view clock T X Y src sq (CH * (4 * C * (1 + 2 * β' ^ 2 * C) / c)) z :=
  Transport.a4e_of_backward child hc hc1 hC hη0 hη hCH rows hT3 hdm hrow

/-- The per-stage bound `B` produced from the two comparisons. -/
def stageB (d : ℕ) (β CH tol₀ tol₁ : ℝ) (u : E) (a : ℝ) : ℝ :=
  2 * d * (CH * (((1+β)*‖u‖)^2 * a + tol₀) + CH * (((1+β)*‖u‖)^2 * a + tol₁))

theorem stageB_nonneg {β CH tol₀ tol₁ a : ℝ} (u : E) (hCH : 0 ≤ CH) (ha : 0 ≤ a)
    (h₀ : 0 ≤ tol₀) (h₁ : 0 ≤ tol₁) : 0 ≤ stageB d β CH tol₀ tol₁ u a := by
  unfold stageB; positivity

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem slotSq_nonneg (X Y : Z → Fin d → E) (z : Z) : 0 ≤ slotSq X Y z :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clippedMean_nonneg (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (X Y : Z → Fin d → E) (z : Z) : 0 ≤ clippedMean P view clock T X Y z := by
  unfold clippedMean
  split
  · exact div_nonneg (slotSq_nonneg X Y z) (Nat.cast_nonneg _)
  · exact le_rfl

/-- (A4e) twice, with their end bounds and (A1)'s latent test, give the fixed-reference
trial `hfixed` of `paid_stage_cost` for every retained set of a piece. -/
theorem StageComparison.fixedTrial (hd : 2 ≤ d) (hinj : P.PortInj)
    {child : Z → Fin d → Z} {view : Z → Slot P}
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    {clock : Z → ℝ} {T : ℝ} {w : List V} {i : ℕ} {u : E} {common : Z → Finset V}
    {emit : ℕ → Finset V} {L₀ L₁ : Finset V} {β CH tol₀ tol₁ : ℝ}
    (S : StageComparison P child view clock T w i u common emit L₀ L₁ β CH tol₀ tol₁)
    (hem : ∀ k < i, emit k ⊆ nbAt G w k) (h₀ : L₀ ⊆ nbAt G w i) (h₁ : L₁ ⊆ nbAt G w i)
    (hCH : 0 ≤ CH) {I : Finset ℕ} (a : ℝ) :
    FixedTrial P w i a child view clock T
      (fun J : PieceTag I => slotSq S.X (S.R J.val)) (stageB d β CH tol₀ tol₁ u a) := by
  intro J z s hs hT hJ hi ha n
  have hlive : (view z).val ≠ none := by simp [hs]
  obtain ⟨hA, N0, hN0⟩ := S.pair z hlive hT
  obtain ⟨hA', N1, hN1⟩ := S.ref J.val z hJ hi hlive hT
  have hp : raw child (clippedMean P view clock T S.X S.D) n z ≤
      CH * (raw child (maskSource P view S.work₀ u S.latent (localMask common emit i L₀)
        (localMask common emit i L₁)) (max n N0) z + level child S.sq₀ (max n N0) z) :=
    (Transport.raw_le_raw child (clippedMean_nonneg P view clock T S.X S.D)
      (le_max_left n N0) z).trans (hA (max n N0))
  have hr : raw child (clippedMean P view clock T S.D ((fun J : PieceTag I => S.R J.val) J)) n z ≤
      CH * (raw child (maskSource P view S.work₁ u S.latent (localMask common emit i L₀)
        (fun t => refMask (common t) emit i J.val)) (max n N1) z +
        level child (S.sq₁ J.val) (max n N1) z) :=
    (Transport.raw_le_raw child (clippedMean_nonneg P view clock T S.D (S.R J.val))
      (le_max_left n N1) z).trans (hA' (max n N1))
  have key := fixed_trial_via_comparisons P hd hinj child view hstep clock T S.X S.D
    (fun J : PieceTag I => S.R J.val) S.work₀ S.work₁ u S.latent S.test w hJ hi common emit
    hem L₀ L₁ h₀ h₁ n (max n N0) (max n N1) z hs ha hCH _ _ hp hr
  refine key.trans ?_
  have e0 := hN0 (max n N0) (le_max_right _ _)
  have e1 := hN1 (max n N1) (le_max_right _ _)
  unfold stageB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl e0) hCH)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl e1) hCH)

/-- (H1b) for one target from the fixed-reference trials of both signs, through the
stage count `1 + 1/(1 − Θ)` of `paid_stage_cost`. -/
theorem h1b_of_fixedTrial (hd : 2 ≤ d) (hinj : P.PortInj) {I : Finset ℕ}
    (w : List V) (b i : ℕ) (a : ℝ) (c : PieceTag I → V → ℕ)
    {ε Θ : ℝ} (hε : ε < a) (hΘ : Θ < 1)
    (hc : ∀ (J : PieceTag I) (x : V),
      (∑ j ∈ J.val.filter (fun k => Far b (c J x) k), greenN G d x (nbAt G w j)) ≤ ε ∧
      ChartBudget G d x ((J.val.filter (fun k => Far b (c J x) k)).biUnion (nbAt G w)) a Θ)
    (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (clock : Z → ℝ) (T : ℝ) (hclock : ∀ z j, clock z ≤ clock (child z j))
    (Fp Fa : PieceTag I → Z → ℝ) (hFp : ∀ J z, 0 ≤ Fp J z) (hFa : ∀ J z, 0 ≤ Fa J z)
    {Bp Ba : ℝ} (hBp : 0 ≤ Bp) (hBa : 0 ≤ Ba)
    (hp : FixedTrial P w i a child view clock T Fp Bp)
    (ha : FixedTrial P w i a child view clock T Fa Ba) :
    H1bBound P w b i a c child view clock T Fp Fa ((Bp + Ba) * (1 + (1-Θ)⁻¹)) := by
  intro N y hy
  have h1 := paid_stage_cost P w b i a c hd hinj hε hΘ hc child view hstep clock T hclock
    Fp hFp hBp hp N y hy
  have h2 := paid_stage_cost P w b i a c hd hinj hε hΘ hc child view hstep clock T hclock
    Fa hFa hBa ha N y hy
  rw [add_mul]
  exact add_le_add h1 h2

/-- (H1b) for one target from the two (A4e) comparisons of each sign. -/
theorem h1b_of_comparisons (hd : 2 ≤ d) (hinj : P.PortInj) {I : Finset ℕ}
    (w : List V) (b i : ℕ) (a : ℝ) (c : PieceTag I → V → ℕ)
    {ε Θ : ℝ} (hε : ε < a) (hΘ : Θ < 1) (ha0 : 0 ≤ a)
    (hc : ∀ (J : PieceTag I) (x : V),
      (∑ j ∈ J.val.filter (fun k => Far b (c J x) k), greenN G d x (nbAt G w j)) ≤ ε ∧
      ChartBudget G d x ((J.val.filter (fun k => Far b (c J x) k)).biUnion (nbAt G w)) a Θ)
    {child : Z → Fin d → Z} {view : Z → Slot P}
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    {clock : Z → ℝ} {T : ℝ} (hclock : ∀ z j, clock z ≤ clock (child z j))
    {u : E} {common : Z → Finset V} {emit : ℕ → Finset V} {L₀ L₁ : Finset V}
    {β CH tol₀ tol₁ : ℝ}
    (Sp Sa : StageComparison P child view clock T w i u common emit L₀ L₁ β CH tol₀ tol₁)
    (hem : ∀ k < i, emit k ⊆ nbAt G w k) (h₀ : L₀ ⊆ nbAt G w i) (h₁ : L₁ ⊆ nbAt G w i)
    (hCH : 0 ≤ CH) (ht₀ : 0 ≤ tol₀) (ht₁ : 0 ≤ tol₁) :
    H1bBound P w b i a c child view clock T
      (fun J => slotSq Sp.X (Sp.R J.val)) (fun J => slotSq Sa.X (Sa.R J.val))
      (2 * stageB d β CH tol₀ tol₁ u a * (1 + (1-Θ)⁻¹)) := by
  have hB := stageB_nonneg (d := d) (β := β) u hCH ha0 ht₀ ht₁
  have h := h1b_of_fixedTrial P hd hinj w b i a c hε hΘ hc child view hstep clock T hclock
    _ _ (fun _ z => slotSq_nonneg _ _ z) (fun _ z => slotSq_nonneg _ _ z) hB hB
    (Sp.fixedTrial P hd hinj hstep hem h₀ h₁ hCH a)
    (Sa.fixedTrial P hd hinj hstep hem h₀ h₁ hCH a)
  rwa [← two_mul] at h

end Stage

/-- (H1b) on the (G5) partition of a word `w` at orders `m, r` (`Θ = L^{−r}`): one partition
into at most `L^{κ+10+e+6m+3r+3δ}` pieces, centres chosen before the threshold with at most
`2b+1` near indices, and for every threshold `a` with `0 < a`, `a⁻¹ ≤ L^m`, every injective
port numbering, every physical process projecting to the slot tree, every target `i` and every
pair of sign comparisons, (H1b) with `tol = 2·stageB·(1 + (1 − L^{−r})⁻¹)`. -/
def PlanH1b (E : Type*) [SeminormedAddCommGroup E] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d b κ e δ : ℕ) (L : ℝ) (w : List V)
    (m r : ℕ) : Prop :=
  ∃ (K : ℕ) (brk : ℕ → ℕ),
    (K:ℝ) ≤ L^(κ+10+e+6*m+3*r+3*δ) ∧
    brk 0 = 0 ∧ brk K = w.length ∧ (∀ k < K, brk k < brk (k+1)) ∧
    ∀ k < K,
      ∃ c : PieceTag (Ico (brk k) (brk (k+1))) → V → ℕ,
        (∀ (J : PieceTag (Ico (brk k) (brk (k+1)))) (x : V),
          (J.val.filter (fun j => ¬Far b (c J x) j)).card ≤ 2*b+1) ∧
        ∀ a : ℝ, 0 < a → a⁻¹ ≤ L^m →
        ∀ (P : PortNumbering G d), P.PortInj →
        ∀ (Z : Type) (child : Z → Fin d → Z) (view : Z → Slot P),
          (∀ z j, view (child z j) = step P (view z) j) →
        ∀ (clock : Z → ℝ) (T : ℝ), (∀ z j, clock z ≤ clock (child z j)) →
        ∀ (i : ℕ) (u : E) (common : Z → Finset V) (emit : ℕ → Finset V)
          (L₀ L₁ : Finset V) (β CH tol₀ tol₁ : ℝ)
          (Sp Sa : StageComparison P child view clock T w i u common emit L₀ L₁ β CH tol₀ tol₁),
          (∀ k < i, emit k ⊆ nbAt G w k) → L₀ ⊆ nbAt G w i → L₁ ⊆ nbAt G w i →
          0 ≤ CH → 0 ≤ tol₀ → 0 ≤ tol₁ →
          H1bBound P w b i a c child view clock T
            (fun J => slotSq Sp.X (Sp.R J.val)) (fun J => slotSq Sa.X (Sa.R J.val))
            (2 * stageB d β CH tol₀ tol₁ u a * (1 + (1-(L^r)⁻¹)⁻¹))

section Plan
variable {E : Type*} [SeminormedAddCommGroup E] {V : Type} {d : ℕ}
  [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- (H1b) on the actual (G5) partition of a `CrossingPlan`. -/
theorem h1b_of_plan {b κ e δ : ℕ} {L : ℝ} (hd : 2 ≤ d) {w : List V}
    (hw : CrossingPlan G d b κ e δ L w) (m r : ℕ) (hΘ : (L^r)⁻¹ < 1) :
    PlanH1b E G d b κ e δ L w m r := by
  obtain ⟨hε, K, brk, hK, h0, hlen, hinc, hcell⟩ := hw m r
  refine ⟨K, brk, hK, h0, hlen, hinc, ?_⟩
  intro k hk
  let I := Ico (brk k) (brk (k+1))
  choose c hc using fun (J : PieceTag I) (x : V) => (hcell k hk).2 J.val J.property x
  refine ⟨c, fun J x => (hc J x).1, ?_⟩
  intro a ha hm P hinj Z child view hstep clock T hclock i u common emit L₀ L₁ β CH tol₀ tol₁
    Sp Sa hem h₀ h₁ hCH ht₀ ht₁
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    have h4 := (((hc (⟨∅, empty_subset _⟩ : PieceTag I) x).2.2) a ha hm).1
    have hεa : (L^(2*m+2+r+δ))⁻¹ < a := by
      have := hε
      linarith
    exact h1b_of_comparisons P hd hinj w b i a c hεa hΘ ha.le
      (fun J x => ⟨(hc J x).2.1, ((hc J x).2.2 a ha hm).2.2⟩)
      hstep hclock Sp Sa hem h₀ h₁ hCH ht₀ ht₁
  · exact h1b_of_comparisons P hd hinj w b i a c (ε := a - 1) (by linarith) hΘ ha.le
      (fun _ x => (hV ⟨x⟩).elim) hstep hclock Sp Sa hem h₀ h₁ hCH ht₀ ht₁

end Plan

/-- (H1b) off one stopped bare event, for every prefix of the stopped word: compose
`PhysicalCrossing.stopped_chart_crossings` with `h1b_of_plan`. The constants `Cb, e, δ` depend
only on `d`, and `κ` only on `d` and `A`; the exceptional event has bare-run probability
`≤ e^{−AL}` and is chosen before the prefix, the orders `m, r`, the threshold, the port
numbering, the target and the comparisons. -/
theorem h1b_off_stopped_event {E : Type*} [SeminormedAddCommGroup E] {d : ℕ} (hd : 2 ≤ d) :
    ∃ (Cb : ℝ) (e δ : ℕ), 0 < Cb ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ L : ℝ, 2 + Real.log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (Ev : List W → Prop) (dec : DecidablePred Ev),
        @runProb W _ _ G _ d q Ev dec ≤ Real.exp (-(A*L)) ∧
        ∀ l, ¬Ev l → ∀ (p m r : ℕ), (L^r)⁻¹ < 1 →
          PlanH1b E G d ⌈Cb * L⌉₊ κ e δ L ((word q l).take p) m r := by
  obtain ⟨Cb, e, δ, hCb, hst⟩ := stopped_chart_crossings hd
  refine ⟨Cb, e, δ, hCb, ?_⟩
  intro A hA
  obtain ⟨κ, hκ⟩ := hst A hA
  refine ⟨κ, ?_⟩
  intro W _ _ G _ hdeg L hL q hq
  obtain ⟨Ev, dec, hEv, hg⟩ := hκ W G hdeg L hL q hq
  refine ⟨Ev, dec, hEv, ?_⟩
  intro l hl p m r hΘ
  exact h1b_of_plan hd (hg l hl p).2 m r hΘ


end CriticalCounting.HardCore.D2
