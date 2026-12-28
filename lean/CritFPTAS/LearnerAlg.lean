import CritFPTAS.IntegDefs

/-!
# The concrete Frank–Wolfe learner: definitions and the Hilbert-space model of §4.2

Source: `proof/algorithm.md` §3 (the residual map `𝓡` and its squared norm), §4 (the feasible set
`𝒦`, the linear objective (A5)) and §4.2 (convex fitting).  Node `ALG-LEARNER` (see the docstring
"The learner obligation (orchestrator audit, 2026-12-22)" in `CritFPTAS.HypFit`).

This file contains no stated obligations; every theorem is proved.

## The learner as a definition (free-variable formulation of §4.2)

* `LState d = Fn d × Fn d` — a learner state `x = (a, v)`: the free variables.
* `pinRoot x` — its predictions: `a` with the root value replaced by `1` ("imposing `a(∅) = 1`",
  §3; "the initial `a` remains fixed at one", §4.2), and `v`.  `pinRoot = freeLin + (δ_∅, 0)` with
  `freeLin` linear, so the residual map of the free variables `𝓡 = resLin ∘ pinRoot` is affine, and
  (A5) `2⟨𝓡(x), 𝓡(y) − 𝓡(0)⟩ = 2⟨𝓡(pin x), resLin(free y)⟩` (`objA5_eq`).
* `feasK P R` — the feasible set `K_R`: the product of the two gauge balls `InGauge P R` (§4).
  `convex_feasK`: it is convex (`InGauge.convex_comb`: absolute-weight mixtures of contact readings
  are closed under convex combination).
* `learnerIter γ lin comp x₀` — the iterates `x_{j+1} = comp((1-γ) x_j + γ · lin x_j)`, by
  recursion, for oracle **functions** `lin comp : LState d → LState d`.
* `fwGamma δ K B = δ/(8K²B²)`, `fwXi δ K B = γδ/(16BK)` (§4.2),
  `fwSteps δ K B = ⌈γ⁻¹ log(8B²/(5δ))⌉` (the count of `fw_iterations` with `h₀ = B²`), and
  `learnerOut δ K B lin comp` — the `fwSteps`-th iterate from `0` ("starting at zero in the free
  variables"): **the learner's output**; its predictions are `pinRoot (learnerOut …)`.
* `DeletionTree.fitLoss T b x = loss (pinRoot x)` — the fitting loss `‖𝓡(x)‖²`.

## The oracle specifications (interfaces, not existentials)

* `LinSpec P hd b R δ lin`: on every feasible state `x`, `lin x` is feasible and its value of (A5)
  is within `δ/8` of its value at every feasible point (`linSpec_iff_A5`: literally (A5)).
  Interface to `lin_oracle_poly` + `contact_integration` (LinOracle / IntegContact).
* `CompSpec P hd R ξ comp`: on every feasible state `x`, `comp x` is feasible and within live
  second-norm distance `ξ` of `x`.  Interface to `compression` (IntegCompress).

## The Hilbert-space model (proved)

The loss `DeletionTree.loss` is `‖𝓡(a,v)‖²` for a linear `𝓡` into a Euclidean space:
* `resLin T b : LState d →ₗ RSpace d N` (weighted residual vector), `inner_resLin`:
  `⟪𝓡x, 𝓡y⟫ = lossInner x y`, `norm_resLin_sq`: `‖𝓡x‖² = loss x`;
* `embed T : LState d →ₗ LSpace d N` (weighted live coordinates), `norm_embed_sq`:
  `‖embed x‖² = liveNormSq x` (the live second norm summed over levels and both components);
* `resCLM T b : LSpace →L RSpace` with `resCLM_embed : resCLM (embed x) = 𝓡 x` and
  `norm_resCLM_le : ‖resCLM‖ ≤ K` whenever `loss ≤ K² · liveNormSq` (the operator bound).
This is what lets `fw_gap_bound` (abstract inner-product spaces) run on the actual iterates.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-! ## Gauge balls are convex -/

section Gauge

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Linear combinations of gauge-bounded functions: the absolute weights add. -/
theorem InGauge.lin_comb {P : DirectedProblem V d} {R R' : ℝ} {f g : Fn d}
    (hf : InGauge P R f) (hg : InGauge P R' g) (α β : ℝ) :
    InGauge P (|α| * R + |β| * R') (α • f + β • g) := by
  obtain ⟨ι, hι, c, gf, hc, hgf, hfe⟩ := hf
  obtain ⟨ι', hι', c', gg, hc', hgg, hge⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim (fun i => α * c i) (fun j => β * c' j),
    Sum.elim gf gg, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, abs_mul, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg α))
      (mul_le_mul_of_nonneg_left hc' (abs_nonneg β))
  · rintro (i | j)
    · exact hgf i
    · exact hgg j
  · intro t w
    rw [Fintype.sum_sum_type]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfe, hge, Sum.elim_inl, Sum.elim_inr,
      Finset.mul_sum, mul_assoc]

/-- **Convex combinations stay in the gauge ball** (`InGauge` allows absolute-weight mixtures). -/
theorem InGauge.convex_comb {P : DirectedProblem V d} {R : ℝ} {f g : Fn d}
    (hf : InGauge P R f) (hg : InGauge P R g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    InGauge P R ((1 - θ) • f + θ • g) := by
  have h := hf.lin_comb hg (1 - θ) θ
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ), abs_of_nonneg h0,
    show (1 - θ) * R + θ * R = R by ring] at h

/-- The gauge ball is convex. -/
theorem convex_inGauge (P : DirectedProblem V d) (R : ℝ) :
    Convex ℝ {f : Fn d | InGauge P R f} := by
  intro f hf g hg α β hα hβ hαβ
  have h := InGauge.lin_comb hf hg α β
  rw [abs_of_nonneg hα, abs_of_nonneg hβ, ← add_mul, hαβ, one_mul] at h
  exact h

/-- The root indicator `δ_∅` (`1` on the empty history, `0` elsewhere). -/
def rootInd (d : ℕ) : Fn d := fun t _ => if t = 0 then 1 else 0

/-- `δ_∅` is a contact reading: `E = ℝ`, unit endpoints `1`, the zero law (a sub-probability law),
so the aggregate vanishes after the first (live) departure from the root. -/
theorem isContactReading_rootInd (P : DirectedProblem V d) : IsContactReading P (rootInd d) := by
  refine ⟨0, Unit, ℝ, inferInstance, inferInstance, inferInstance, 1, 1, fun _ _ _ => 0,
    fun _ _ _ => 0, by simp, by simp, fun _ _ _ => by simp,
    fun _ _ => ⟨fun _ => le_rfl, by simp⟩, ?_⟩
  have key : ∀ (t : ℕ) (w : Word d (t + 1)),
      localAgg P 0 (α := Unit) (1 : ℝ) (fun _ _ _ => (0 : ℝ →L[ℝ] ℝ)) (fun _ _ _ => (0 : ℝ))
        (t + 1) w = 0 := by
    intro t
    induction t with
    | zero =>
      intro w
      simp [localAgg, localStep, DirectedProblem.run]
    | succ t ih =>
      intro w
      rw [localAgg, ih]
      simp
  intro t w
  cases t with
  | zero => simp [rootInd, localAgg]
  | succ t => rw [key]; simp [rootInd]

end Gauge

/-! ## Learner states, the pinned initial condition, and the feasible set `K_R` -/

/-- A learner state: a pair `(a, v)` of predictions for `(DA, DAz)` (algorithm.md §3), read as the
free variables of §4.2 (the root value of `a` is not a variable; it is pinned to `1` by `pinRoot`). -/
abbrev LState (d : ℕ) := Fn d × Fn d

section Pin

variable {d : ℕ}

/-- The constant part `(δ_∅, 0)` of the pinned predictions. -/
def rootPair (d : ℕ) : LState d := (rootInd d, 0)

/-- The free (linear) part of a state: the root value of `a` removed. -/
noncomputable def freeLin : LState d →ₗ[ℝ] LState d where
  toFun x := (x.1 - x.1 0 (hroot d) • rootInd d, x.2)
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Pi.add_apply, add_smul]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

/-- **Imposing `a(∅) = 1`** (algorithm.md §3, §4.2 "the initial `a` remains fixed at one"): the
predictions of a state `x` are `a` with its root value replaced by `1`, and `v`. -/
noncomputable def pinRoot (x : LState d) : LState d :=
  (x.1 + (1 - x.1 0 (hroot d)) • rootInd d, x.2)

theorem word_zero_eq (w : Word d 0) : w = hroot d := funext fun i => i.elim0

theorem pinRoot_eq (x : LState d) : pinRoot x = freeLin x + rootPair d := by
  refine Prod.ext ?_ ?_
  · simp only [pinRoot, freeLin, rootPair, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, sub_smul,
      one_smul]
    abel
  · simp [pinRoot, freeLin, rootPair]

theorem pinRoot_zero : pinRoot (0 : LState d) = rootPair d := by
  rw [pinRoot_eq, map_zero, zero_add]

theorem pinRoot_root (x : LState d) : (pinRoot x).1 0 (hroot d) = 1 := by
  simp [pinRoot, rootInd]

theorem pinRoot_of_root {x : LState d} (h : x.1 0 (hroot d) = 1) : pinRoot x = x := by
  simp [pinRoot, h]

theorem pinRoot_fst_succ (x : LState d) (t : ℕ) (w : Word d (t + 1)) :
    (pinRoot x).1 (t + 1) w = x.1 (t + 1) w := by
  simp [pinRoot, rootInd]

theorem freeLin_fst_sq_le (x : LState d) (t : ℕ) (w : Word d t) :
    (freeLin x).1 t w ^ 2 ≤ x.1 t w ^ 2 := by
  cases t with
  | zero =>
    rw [word_zero_eq w]
    simp [freeLin, rootInd]
    positivity
  | succ t => simp [freeLin, rootInd]

end Pin

section Feasible

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **The feasible set `K_R`** (algorithm.md §4: "the product `𝒦` of the gauge balls"): both
components in the gauge ball of radius `R` on the directed problem `P`. -/
def feasK (P : DirectedProblem V d) (R : ℝ) : Set (LState d) :=
  {x | InGauge P R x.1 ∧ InGauge P R x.2}

theorem feasK_mix {P : DirectedProblem V d} {R : ℝ} {x y : LState d} (hx : x ∈ feasK P R)
    (hy : y ∈ feasK P R) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • x + θ • y ∈ feasK P R := by
  obtain ⟨hxa, hxv⟩ := hx
  obtain ⟨hya, hyv⟩ := hy
  refine ⟨?_, ?_⟩
  · simpa only [Prod.fst_add, Prod.smul_fst] using hxa.convex_comb hya h0 h1
  · simpa only [Prod.snd_add, Prod.smul_snd] using hxv.convex_comb hyv h0 h1

/-- `K_R` is convex. -/
theorem convex_feasK (P : DirectedProblem V d) (R : ℝ) : Convex ℝ (feasK P R) := by
  intro x hx y hy α β hα hβ hαβ
  have hα' : α = 1 - β := by linarith
  subst hα'
  exact feasK_mix hx hy hβ (by linarith)

/-- The start `0` ("zero in the free variables", §4.2) is feasible. -/
theorem zero_mem_feasK (P : DirectedProblem V d) {R : ℝ} (hR : 0 ≤ R) :
    (0 : LState d) ∈ feasK P R :=
  ⟨(inGauge_zero P).mono hR, (inGauge_zero P).mono hR⟩

/-- Feasible predictions are bounded by `R` at every history. -/
theorem feasK_abs_le {P : DirectedProblem V d} {R : ℝ} {x : LState d} (hx : x ∈ feasK P R)
    (t : ℕ) (w : Word d t) : |x.1 t w| ≤ R ∧ |x.2 t w| ≤ R :=
  ⟨hx.1.abs_le t w, hx.2.abs_le t w⟩

/-- The pinned predictions of a state stay in a gauge ball: `a + (1 − a(∅)) δ_∅` has gauge
`≤ R + |1 − a(∅)|`, since `δ_∅` is a contact reading (`isContactReading_rootInd`). -/
theorem inGauge_pinRoot {P : DirectedProblem V d} {R : ℝ} {x : LState d} (hx : InGauge P R x.1) :
    InGauge P (R + |1 - x.1 0 (hroot d)|) (pinRoot x).1 := by
  have h := hx.lin_comb (isContactReading_rootInd P).inGauge_one 1 (1 - x.1 0 (hroot d))
  rw [abs_one, one_mul, mul_one, one_smul] at h
  exact h

/-- The pinned predictions of a feasible state are bounded by `R ≥ 1`. -/
theorem feasK_pinRoot_abs_le {P : DirectedProblem V d} {R : ℝ} (hR : 1 ≤ R) {x : LState d}
    (hx : x ∈ feasK P R) (t : ℕ) (w : Word d t) :
    |(pinRoot x).1 t w| ≤ R ∧ |(pinRoot x).2 t w| ≤ R := by
  refine ⟨?_, (feasK_abs_le hx t w).2⟩
  cases t with
  | zero => rw [word_zero_eq w, pinRoot_root]; simpa using hR
  | succ t => rw [pinRoot_fst_succ]; exact (feasK_abs_le hx _ w).1

end Feasible

/-! ## The concrete learner -/

section Learner

variable {d : ℕ}

/-- Step size `γ = δ/(8K²B²)` (algorithm.md §4.2). -/
noncomputable def fwGamma (δ K B : ℝ) : ℝ := δ / (8 * K ^ 2 * B ^ 2)

/-- Compression accuracy `ξ = γδ/(16BK)` (algorithm.md §4.2). -/
noncomputable def fwXi (δ K B : ℝ) : ℝ := fwGamma δ K B * δ / (16 * B * K)

/-- Iteration count `⌈γ⁻¹ log(8B²/(5δ))⌉` (`fw_iterations` with initial gap `h₀ ≤ B²`); this is
`O(γ⁻¹ log((B+1)/δ))` as in §4.2. -/
noncomputable def fwSteps (δ K B : ℝ) : ℕ :=
  ⌈Real.log (8 * B ^ 2 / (5 * δ)) / fwGamma δ K B⌉₊

/-- **The Frank–Wolfe iterates** with oracle procedures `lin` (linear oracle) and `comp`
(compression): `x₀` given, `x_{j+1} = comp((1-γ) x_j + γ · lin x_j)`. -/
noncomputable def learnerIter (γ : ℝ) (lin comp : LState d → LState d) (x₀ : LState d) :
    ℕ → LState d
  | 0 => x₀
  | j + 1 => comp ((1 - γ) • learnerIter γ lin comp x₀ j + γ • lin (learnerIter γ lin comp x₀ j))

/-- **The learner's output**: `fwSteps δ K B` iterations from `0` with step `fwGamma δ K B`.  Its
predictions are `pinRoot (learnerOut …)`. -/
noncomputable def learnerOut (δ K B : ℝ) (lin comp : LState d → LState d) : LState d :=
  learnerIter (fwGamma δ K B) lin comp 0 (fwSteps δ K B)

theorem learnerIter_zero (γ : ℝ) (lin comp : LState d → LState d) (x₀ : LState d) :
    learnerIter γ lin comp x₀ 0 = x₀ := rfl

theorem learnerIter_succ (γ : ℝ) (lin comp : LState d → LState d) (x₀ : LState d) (j : ℕ) :
    learnerIter γ lin comp x₀ (j + 1) =
      comp ((1 - γ) • learnerIter γ lin comp x₀ j + γ • lin (learnerIter γ lin comp x₀ j)) := rfl

end Learner

/-! ## Linearity of the residual map -/

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

theorem Xs_add (b : Factor d) (v v' : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) :
    ∀ i : ℕ, T.Xs b (v + v') w π i = T.Xs b v w π i + T.Xs b v' w π i
  | 0 => by simp only [Xs, Pi.add_apply, add_div]
  | i + 1 => by
    simp only [Xs]
    split_ifs
    · simp only [Pi.add_apply, add_div]
    · rw [Xs_add b v v' w π i, add_div]
    · exact Xs_add b v v' w π i

theorem Xs_smul (b : Factor d) (c : ℝ) (v : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) : ∀ i : ℕ, T.Xs b (c • v) w π i = c * T.Xs b v w π i
  | 0 => by simp only [Xs, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  | i + 1 => by
    simp only [Xs]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    · rw [Xs_smul b c v w π i, mul_div_assoc]
    · exact Xs_smul b c v w π i

theorem res_add (b : Factor d) (a v a' v' : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    T.res b (a + a') (v + v') w π k = T.res b a v w π k + T.res b a' v' w π k := by
  unfold res
  split_ifs
  · simp only [Pi.add_apply, Xs_add]
    ring
  · simp
  · simp only [Pi.add_apply, Xs_add]
    ring

theorem res_smul (b : Factor d) (c : ℝ) (a v : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    T.res b (c • a) (c • v) w π k = c * T.res b a v w π k := by
  unfold res
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, Xs_smul]
    ring
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, Xs_smul]
    ring

/-! ## The residual bilinear form and the live norm -/

open Classical in
/-- **The residual bilinear form** `⟨𝓡(x), 𝓡(y)⟩` (same measures as `loss`). -/
noncomputable def lossInner (b : Factor d) (x y : LState d) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ w : Word d t,
    if T.live w then
      mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1),
          T.res b x.1 x.2 w π k * T.res b y.1 y.2 w π k)
    else 0

theorem lossInner_self (b : Factor d) (x : LState d) : T.lossInner b x x = T.loss b x.1 x.2 := by
  unfold lossInner loss
  simp only [sq]

/-- The live second norm of a state, squared: `∑_{t<N} (‖a‖²_{μ_t} + ‖v‖²_{μ_t})` — the norm in
which compression is measured (`compression`, IntegCompress) and the fitting norm of `loss_le_dist`. -/
noncomputable def liveNormSq (x : LState d) : ℝ :=
  ∑ t ∈ Finset.range N, (T.levelNormSq x.1 t + T.levelNormSq x.2 t)

theorem mass_nonneg' (t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity

theorem mass_pos' (hd : 0 < d) (t : ℕ) : 0 < mass d t := by
  unfold mass
  have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos d) hd
  positivity

theorem levelNormSq_nonneg (f : Fn d) (t : ℕ) : 0 ≤ T.levelNormSq f t := by
  unfold levelNormSq
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact mul_nonneg (mass_nonneg' t) (sq_nonneg _)
  · exact le_rfl

theorem liveNormSq_nonneg (x : LState d) : 0 ≤ T.liveNormSq x :=
  Finset.sum_nonneg fun t _ => add_nonneg (T.levelNormSq_nonneg _ t) (T.levelNormSq_nonneg _ t)

theorem loss_nonneg (b : Factor d) (a v : Fn d) : 0 ≤ T.loss b a v := by
  unfold loss
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · refine mul_nonneg (mass_nonneg' t) (mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- The total mass of all histories of length `t` is one. -/
theorem card_mul_mass (hd : 0 < d) (t : ℕ) : (Fintype.card (Word d t) : ℝ) * mass d t = 1 := by
  have hc : Fintype.card (Word d t) = (d.factorial * d) ^ t := by
    simp [Word, Letter, Fintype.card_prod, Fintype.card_perm]
  have hne : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos d) hd).ne'
  rw [hc, mass]
  push_cast
  rw [← mul_pow]
  push_cast at hne
  rw [mul_inv_cancel₀ hne, one_pow]

/-- A pointwise bound `|f| ≤ M` gives `‖f‖²_{μ_t} ≤ M²`. -/
theorem levelNormSq_le_of_abs_le (hd : 0 < d) {f : Fn d} {M : ℝ} (t : ℕ)
    (hf : ∀ w : Word d t, |f t w| ≤ M) : T.levelNormSq f t ≤ M ^ 2 := by
  classical
  unfold levelNormSq
  calc ∑ w : Word d t, (if T.live w then mass d t * f t w ^ 2 else 0)
      ≤ ∑ _w : Word d t, mass d t * M ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h2 : f t w ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf w) 2
        split_ifs
        · exact mul_le_mul_of_nonneg_left h2 (mass_nonneg' t)
        · exact mul_nonneg (mass_nonneg' t) (sq_nonneg _)
    _ = ((Fintype.card (Word d t) : ℝ) * mass d t) * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = M ^ 2 := by rw [card_mul_mass hd, one_mul]

/-! ## The Euclidean model -/

/-- Coordinates of the live second norm: (component, level `t < N`, history). -/
abbrev LIdx (d N : ℕ) := (Σ t : Fin N, Word d t) ⊕ (Σ t : Fin N, Word d t)

/-- The Euclidean space carrying the live second norm. -/
abbrev LSpace (d N : ℕ) := EuclideanSpace ℝ (LIdx d N)

/-- Coordinates of the residual vector: (level `t < N`, history, order, residual index). -/
abbrev RIdx (d N : ℕ) := Σ t : Fin N, Word d t × Equiv.Perm (Fin d) × Fin (d + 1)

/-- The Euclidean space of residual vectors. -/
abbrev RSpace (d N : ℕ) := EuclideanSpace ℝ (RIdx d N)

open Classical in
/-- Weighted live coordinates `√(mass) · x` of a state (zero off the live histories). -/
noncomputable def embedFun (x : LState d) : LIdx d N → ℝ
  | Sum.inl p => if T.live p.2 then Real.sqrt (mass d p.1) * x.1 p.1 p.2 else 0
  | Sum.inr p => if T.live p.2 then Real.sqrt (mass d p.1) * x.2 p.1 p.2 else 0

/-- The embedding of states into the live `L²` space. -/
noncomputable def embed : LState d →ₗ[ℝ] LSpace d N where
  toFun x := WithLp.toLp 2 (T.embedFun x)
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    funext i
    rcases i with p | p <;>
      simp only [embedFun, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    funext i
    rcases i with p | p <;>
      simp only [embedFun, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;>
      split_ifs <;> ring

open Classical in
/-- The weighted residual vector `√(mass/d!) · r` (zero off the live histories). -/
noncomputable def resFun (b : Factor d) (x : LState d) : RIdx d N → ℝ := fun p =>
  if T.live p.2.1 then
    Real.sqrt (mass d p.1 * ((d.factorial : ℝ))⁻¹) * T.res b x.1 x.2 p.2.1 p.2.2.1 p.2.2.2
  else 0

/-- **The residual map `𝓡`** as a linear map into a Euclidean space. -/
noncomputable def resLin (b : Factor d) : LState d →ₗ[ℝ] RSpace d N where
  toFun x := WithLp.toLp 2 (T.resFun b x)
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    funext p
    simp only [resFun, Pi.add_apply, Prod.fst_add, Prod.snd_add, T.res_add]
    split_ifs <;> ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    funext p
    simp only [resFun, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, T.res_smul]
    split_ifs <;> ring

/-- A section of `embed`: read the live coordinates back (zero beyond level `N`). -/
noncomputable def sect : LSpace d N →ₗ[ℝ] LState d where
  toFun e :=
    (fun t w => if h : t < N then e.ofLp (Sum.inl ⟨⟨t, h⟩, w⟩) / Real.sqrt (mass d t) else 0,
     fun t w => if h : t < N then e.ofLp (Sum.inr ⟨⟨t, h⟩, w⟩) / Real.sqrt (mass d t) else 0)
  map_add' e e' := by
    refine Prod.ext (funext fun t => funext fun w => ?_) (funext fun t => funext fun w => ?_) <;>
      simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      split_ifs <;> simp [add_div]
  map_smul' c e := by
    refine Prod.ext (funext fun t => funext fun w => ?_) (funext fun t => funext fun w => ?_) <;>
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
        RingHom.id_apply] <;>
      split_ifs <;> simp [mul_div_assoc]

/-- The residual map read on the live `L²` space: `𝓡 ∘ sect`, continuous (finite dimension). -/
noncomputable def resCLM (b : Factor d) : LSpace d N →L[ℝ] RSpace d N :=
  LinearMap.toContinuousLinearMap ((T.resLin b).comp sect)

theorem resCLM_apply (b : Factor d) (e : LSpace d N) : T.resCLM b e = T.resLin b (sect e) := rfl

/-! ## The Euclidean identities -/

/-- `⟪𝓡x, 𝓡y⟫ = lossInner x y`. -/
theorem inner_resLin (b : Factor d) (x y : LState d) :
    ⟪T.resLin b x, T.resLin b y⟫ = T.lossInner b x y := by
  classical
  show ⟪WithLp.toLp 2 (T.resFun b x), WithLp.toLp 2 (T.resFun b y)⟫ = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_sigma]
  unfold lossInner
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [resFun]
  by_cases hw : T.live w
  · simp only [if_pos hw]
    have hm : Real.sqrt (mass d t * ((d.factorial : ℝ))⁻¹) *
        Real.sqrt (mass d t * ((d.factorial : ℝ))⁻¹) = mass d t * ((d.factorial : ℝ))⁻¹ :=
      Real.mul_self_sqrt (mul_nonneg (mass_nonneg' _) (by positivity))
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show ∀ c r r' : ℝ, c * r' * (c * r) = (c * c) * (r * r') from fun c r r' => by ring, hm]
    ring
  · simp only [if_neg hw, mul_zero, Finset.sum_const_zero]

/-- `‖𝓡x‖² = loss x`: the loss is the squared norm of the residual vector (algorithm.md §3). -/
theorem norm_resLin_sq (b : Factor d) (x : LState d) :
    ‖T.resLin b x‖ ^ 2 = T.loss b x.1 x.2 := by
  rw [← real_inner_self_eq_norm_sq, inner_resLin, lossInner_self]

/-- `‖embed x‖² = liveNormSq x`. -/
theorem norm_embed_sq (x : LState d) : ‖T.embed x‖ ^ 2 = T.liveNormSq x := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  show ⟪WithLp.toLp 2 (T.embedFun x), WithLp.toLp 2 (T.embedFun x)⟫ = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  unfold liveNormSq
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold levelNormSq
  have key : ∀ (c : Prop) [Decidable c] (a : ℝ),
      (if c then Real.sqrt (mass d t) * a else 0) * (if c then Real.sqrt (mass d t) * a else 0) =
        if c then mass d t * a ^ 2 else 0 := by
    intro c _ a
    split_ifs
    · rw [show Real.sqrt (mass d t) * a * (Real.sqrt (mass d t) * a) =
          (Real.sqrt (mass d t) * Real.sqrt (mass d t)) * a ^ 2 by ring,
        Real.mul_self_sqrt (mass_nonneg' _)]
    · simp
  simp only [embedFun, key]

theorem mul_div_sqrt_sq_le {m : ℝ} (hm : 0 ≤ m) (a : ℝ) : m * (a / Real.sqrt m) ^ 2 ≤ a * a := by
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul]
    exact mul_self_nonneg a
  · rw [div_pow, Real.sq_sqrt hm]
    rw [mul_div_assoc', mul_comm m, mul_div_assoc, div_self h.ne', mul_one, sq]

/-- The section does not increase the norm: `liveNormSq (sect e) ≤ ‖e‖²`. -/
theorem liveNormSq_sect_le (e : LSpace d N) : T.liveNormSq (sect e) ≤ ‖e‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  unfold liveNormSq
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun t _ => add_le_add ?_ ?_
  · unfold levelNormSq
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [sect, LinearMap.coe_mk, AddHom.coe_mk, dif_pos t.isLt, Fin.eta]
    split_ifs
    · exact mul_div_sqrt_sq_le (mass_nonneg' _) _
    · exact mul_self_nonneg _
  · unfold levelNormSq
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [sect, LinearMap.coe_mk, AddHom.coe_mk, dif_pos t.isLt, Fin.eta]
    split_ifs
    · exact mul_div_sqrt_sq_le (mass_nonneg' _) _
    · exact mul_self_nonneg _

/-- `sect ∘ embed` agrees with the identity on live histories: `liveNormSq (x - sect (embed x)) = 0`. -/
theorem liveNormSq_sub_sect_embed (hd : 0 < d) (x : LState d) :
    T.liveNormSq (x - sect (T.embed x)) = 0 := by
  classical
  unfold liveNormSq
  refine Finset.sum_eq_zero fun t ht => ?_
  have htN : t < N := Finset.mem_range.1 ht
  have hm : Real.sqrt (mass d t) ≠ 0 := (Real.sqrt_pos.2 (mass_pos' hd t)).ne'
  have h0 : ∀ f : Fn d, (∀ w : Word d t, T.live w → f t w = 0) → T.levelNormSq f t = 0 := by
    intro f hf
    unfold levelNormSq
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · simp [hf w hw]
    · rfl
  rw [h0 _ ?_, h0 _ ?_, add_zero]
  · intro w hw
    simp only [Prod.snd_sub, Pi.sub_apply, sect, embed, LinearMap.coe_mk,
      AddHom.coe_mk, dif_pos htN, embedFun, if_pos hw, mul_div_cancel_left₀ _ hm, sub_self]
  · intro w hw
    simp only [Prod.fst_sub, Pi.sub_apply, sect, embed, LinearMap.coe_mk,
      AddHom.coe_mk, dif_pos htN, embedFun, if_pos hw, mul_div_cancel_left₀ _ hm, sub_self]

/-! ## Consequences of an operator bound `loss ≤ K² · liveNormSq` -/

section OpBound

variable (b : Factor d) {K : ℝ} (hop : ∀ x : LState d, T.loss b x.1 x.2 ≤ K ^ 2 * T.liveNormSq x)
include hop

theorem resLin_eq_zero_of_liveNormSq {x : LState d} (hx : T.liveNormSq x = 0) :
    T.resLin b x = 0 := by
  have h := hop x
  rw [hx, mul_zero, ← norm_resLin_sq] at h
  have h2 : ‖T.resLin b x‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- On embedded states the continuous model is the residual map: `resCLM (embed x) = 𝓡 x`. -/
theorem resCLM_embed (hd : 0 < d) (x : LState d) : T.resCLM b (T.embed x) = T.resLin b x := by
  rw [resCLM_apply]
  have h := T.resLin_eq_zero_of_liveNormSq b hop (T.liveNormSq_sub_sect_embed hd x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- The residual vector is bounded by `K · M` on states of live norm `≤ M`. -/
theorem norm_resLin_le (hK : 0 ≤ K) {M : ℝ} (hM : 0 ≤ M) {x : LState d}
    (hx : T.liveNormSq x ≤ M ^ 2) : ‖T.resLin b x‖ ≤ K * M := by
  have h2 : ‖T.resLin b x‖ ^ 2 ≤ (K * M) ^ 2 := by
    rw [norm_resLin_sq]
    calc T.loss b x.1 x.2 ≤ K ^ 2 * T.liveNormSq x := hop x
      _ ≤ K ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hx (sq_nonneg K)
      _ = (K * M) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK hM) two_ne_zero).1 h2

/-- **Operator bound**: `‖resCLM‖ ≤ K`. -/
theorem norm_resCLM_le (hK : 0 ≤ K) : ‖T.resCLM b‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e => ?_
  rw [resCLM_apply]
  refine T.norm_resLin_le b hop hK (norm_nonneg e) ?_
  exact T.liveNormSq_sect_le e

end OpBound

/-- A residual vector of loss `≤ M²` has norm `≤ M`. -/
theorem norm_resLin_le_of_loss (b : Factor d) {M : ℝ} (hM : 0 ≤ M) {x : LState d}
    (hx : T.loss b x.1 x.2 ≤ M ^ 2) : ‖T.resLin b x‖ ≤ M := by
  rw [← norm_resLin_sq] at hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 hx

/-- An embedded state of live norm `≤ ξ²` has norm `≤ ξ`. -/
theorem norm_embed_le {ξ : ℝ} (hξ : 0 ≤ ξ) {x : LState d} (hx : T.liveNormSq x ≤ ξ ^ 2) :
    ‖T.embed x‖ ≤ ξ := by
  rw [← norm_embed_sq] at hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hξ two_ne_zero).1 hx

/-! ## The exact pair and the operator bound from `loss_le_dist` -/

/-- Translating by the exact pair does not change the loss (`res_exact`). -/
theorem loss_add_exact (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (x : LState d) :
    T.loss b (x.1 + T.exactA b) (x.2 + T.exactV b) = T.loss b x.1 x.2 := by
  unfold loss
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · simp only [T.res_add, T.res_exact hd b hb w hw, add_zero]
  · rfl

/-- A pointwise bound `|·| ≤ M` on both components gives `liveNormSq ≤ 2 N M²`. -/
theorem liveNormSq_le_of_abs_le (hd : 0 < d) {x : LState d} {M : ℝ}
    (hx : ∀ t (w : Word d t), |x.1 t w| ≤ M ∧ |x.2 t w| ≤ M) :
    T.liveNormSq x ≤ 2 * N * M ^ 2 := by
  unfold liveNormSq
  calc ∑ t ∈ Finset.range N, (T.levelNormSq x.1 t + T.levelNormSq x.2 t)
      ≤ ∑ _t ∈ Finset.range N, (M ^ 2 + M ^ 2) :=
        Finset.sum_le_sum fun t _ => add_le_add
          (T.levelNormSq_le_of_abs_le hd t fun w => (hx t w).1)
          (T.levelNormSq_le_of_abs_le hd t fun w => (hx t w).2)
    _ = 2 * N * M ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem levelNormSq_le_of_sq_le {f g : Fn d} {t : ℕ} (h : ∀ w : Word d t, f t w ^ 2 ≤ g t w ^ 2) :
    T.levelNormSq f t ≤ T.levelNormSq g t := by
  classical
  unfold levelNormSq
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h w) (mass_nonneg' t)
  · exact le_rfl

/-- Removing the root value of `a` does not increase the live norm. -/
theorem liveNormSq_freeLin_le (u : LState d) : T.liveNormSq (freeLin u) ≤ T.liveNormSq u :=
  Finset.sum_le_sum fun t _ =>
    add_le_add (T.levelNormSq_le_of_sq_le fun w => freeLin_fst_sq_le u t w) le_rfl

/-- **The fitting loss of a state** `x` (algorithm.md §3–4): the loss of its pinned predictions,
`‖𝓡(x)‖²` for the affine residual map `𝓡 = resLin ∘ pinRoot` of the free variables. -/
noncomputable def fitLoss (b : Factor d) (x : LState d) : ℝ := T.loss b (pinRoot x).1 (pinRoot x).2

theorem fitLoss_nonneg (b : Factor d) (x : LState d) : 0 ≤ T.fitLoss b x :=
  T.loss_nonneg b _ _

/-- `fitLoss x = ‖𝓡(free x) + 𝓡(δ_∅, 0)‖²`. -/
theorem fitLoss_eq_norm_sq (b : Factor d) (x : LState d) :
    T.fitLoss b x = ‖T.resLin b (freeLin x) + T.resLin b (rootPair d)‖ ^ 2 := by
  rw [← map_add, ← pinRoot_eq, norm_resLin_sq]
  rfl

end DeletionTree

/-- **Operator bound of `𝓡`** (algorithm.md §3: "as a linear operator ... it has bounded norm on the
direct sum of the prediction spaces"), from `loss_le_dist`: one constant `K ≥ 1`, depending only on
`d` and the lower bound `Kb⁻¹` of the step factors, with `loss ≤ K² · liveNormSq` on every tree. -/
theorem exists_opBound {d : ℕ} (hd : 2 ≤ d) {Kb : ℝ} (hKb : 1 ≤ Kb) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (T : DeletionTree d N) (b : Factor d),
      (∀ t w ℓ, Kb⁻¹ ≤ b t w ℓ) → ∀ x : LState d, T.loss b x.1 x.2 ≤ K ^ 2 * T.liveNormSq x := by
  obtain ⟨C, hC, hL⟩ := DeletionTree.loss_le_dist hd hKb
  refine ⟨max 1 (Real.sqrt C), le_max_left _ _, ?_⟩
  intro N T b hb x
  have hbpos : ∀ t w ℓ, 0 < b t w ℓ := fun t w ℓ =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hb t w ℓ)
  have h1 := hL N T b hb (x.1 + T.exactA b) (x.2 + T.exactV b)
  simp only [add_sub_cancel_right] at h1
  rw [T.loss_add_exact hd b hbpos x] at h1
  have hCK : C ≤ (max 1 (Real.sqrt C)) ^ 2 := by
    calc C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC).symm
      _ ≤ (max 1 (Real.sqrt C)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg C) (le_max_right _ _) 2
  calc T.loss b x.1 x.2 ≤ C * T.liveNormSq x := h1
    _ ≤ (max 1 (Real.sqrt C)) ^ 2 * T.liveNormSq x :=
        mul_le_mul_of_nonneg_right hCK (T.liveNormSq_nonneg x)

/-! ## The oracle specifications -/

section Specs

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Linear-oracle specification** (algorithm.md §4, §4.2: "select `y` within `δ/8` of the minimum
in (A5)").  On every feasible state `x`, `lin x ∈ K_R` and its value of the linear objective (A5)
`y ↦ 2⟨𝓡(x), 𝓡(y) − 𝓡(0)⟩` — with `𝓡 = resLin ∘ pinRoot`, i.e. `2⟨𝓡(pin x), 𝓡(free y)⟩`
(`objA5_eq`) — is within `δ/8` of its value at every feasible point.  The objective separates over
the two components and `K_R` is a product of balls, so this is a pair of linear minimizations over
gauge balls: the interface to `lin_oracle_poly` (LinOracle) and `contact_integration`
(IntegContact). -/
def LinSpec (P : DirectedProblem V d) (hd : 2 ≤ d) (b : Factor d) (R δ : ℝ)
    (lin : LState d → LState d) : Prop :=
  ∀ x ∈ feasK P R, lin x ∈ feasK P R ∧
    ∀ z ∈ feasK P R,
      2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin (lin x)) ≤
        2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin z) + δ / 8

/-- **Compression specification** (algorithm.md §4.2: "compress to distance at most `ξ` inside the
same set").  On every feasible state `x`, `comp x ∈ K_R` and `comp x` is within live second-norm
distance `ξ` of `x`.  Interface to `compression` (IntegCompress), applied per component to `x/R`. -/
def CompSpec (P : DirectedProblem V d) (hd : 2 ≤ d) (R ξ : ℝ) (comp : LState d → LState d) :
    Prop :=
  ∀ x ∈ feasK P R, comp x ∈ feasK P R ∧ (P.toTree hd).liveNormSq (x - comp x) ≤ ξ ^ 2

/-- The objective of `LinSpec` is literally (A5), `2⟨𝓡(x), 𝓡(y) − 𝓡(0)⟩`, for the affine residual
map `𝓡 = resLin ∘ pinRoot` of the free variables. -/
theorem objA5_eq {N : ℕ} (T : DeletionTree d N) (b : Factor d) (x y : LState d) :
    2 * ⟪T.resLin b (pinRoot x), T.resLin b (pinRoot y) - T.resLin b (pinRoot 0)⟫ =
      2 * T.lossInner b (pinRoot x) (freeLin y) := by
  rw [pinRoot_zero, pinRoot_eq y, map_add, add_sub_cancel_right, T.inner_resLin]

/-- `LinSpec` in the literal (A5) form. -/
theorem linSpec_iff_A5 (P : DirectedProblem V d) (hd : 2 ≤ d) (b : Factor d) (R δ : ℝ)
    (lin : LState d → LState d) :
    LinSpec P hd b R δ lin ↔
      ∀ x ∈ feasK P R, lin x ∈ feasK P R ∧ ∀ z ∈ feasK P R,
        2 * ⟪(P.toTree hd).resLin b (pinRoot x),
            (P.toTree hd).resLin b (pinRoot (lin x)) - (P.toTree hd).resLin b (pinRoot 0)⟫ ≤
          2 * ⟪(P.toTree hd).resLin b (pinRoot x),
            (P.toTree hd).resLin b (pinRoot z) - (P.toTree hd).resLin b (pinRoot 0)⟫ + δ / 8 := by
  simp only [objA5_eq]
  rfl

end Specs

end CritFPTAS
